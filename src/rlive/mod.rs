//! IC3 liveness checking with an ordered-shoal certificate.
//!
//! The certificate follows Voiraig's rlive construction: discharged regions
//! form an invariant and their discovery order gives a well-founded rank.

use crate::{
    BlCex, Engine, EngineBase, McBlCertificate, McCertificate, McResult, McState, MpMcResult,
    config::{EngineConfigBase, PreprocConfig},
    ic3::{IC3, IC3Config},
    transys::{
        Transys, TransysIf,
        certify::{BlLivenessProof, BlProof, Restore},
    },
};
use clap::Args;
use derive_more::{Deref, DerefMut};
use log::{debug, warn};
use logicrs::{Lit, LitOrdVec, LitVec, Var, VarSymbols, VarVMap};
use serde::{Deserialize, Serialize};
use std::{mem::take, time::Instant};

enum Reach {
    Proven(Vec<LitVec>),
    Counterexample(BlCex),
    Unknown(McResult),
}

#[derive(Deref, DerefMut)]
pub struct Rlive {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    cfg: RliveConfig,
    ts: Transys,
    /// The normalized, unsimplified system, before any search constraints.
    proof_ts: Transys,
    monitors: Vec<Var>,
    rcfg: IC3Config,
    rts: Transys,
    base_var: Var,
    trace: Vec<LitOrdVec>,
    cex: Vec<BlCex>,
    /// Keep regions grouped and ordered: flattening the invariant cubes loses
    /// the information needed to compare the ranks of arbitrary state pairs.
    shoals: Vec<Lit>,
    rst: Restore,
    /// The constraints that replace reset functions in `ts`; the certificate's invariant keeps them.
    init_constraints: LitVec,
    started: Option<Instant>,
    proven: bool,
}

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct RliveConfig {
    #[deref]
    #[deref_mut]
    #[command(flatten)]
    pub base: EngineConfigBase,

    #[command(flatten)]
    pub preproc: PreprocConfig,
}

impl RliveConfig {
    pub fn validate(&self, num_prop: usize) {
        self.base.validate::<Rlive>(num_prop);
    }
}

impl Rlive {
    fn level(&self) -> usize {
        assert_eq!(self.trace.len(), self.cex.len());
        self.trace.len()
    }

    fn add_trace(&mut self, mut w: BlCex) -> bool {
        for s in w.state.iter_mut().chain(w.input.iter_mut()) {
            s.retain(|l| l.var() != self.base_var);
        }
        let s = LitOrdVec::new(w.state.pop().unwrap());
        w.input.pop();
        self.cex.push(w);
        let repeated = self.trace.iter().any(|t| t == &s);
        self.trace.push(s);
        !repeated
    }

    /// Construct the safe region from IC3's DNF of forbidden cubes. For a
    /// reachability query, restrict its phase latch to the successor phase.
    fn region(ts: &mut Transys, cubes: &[LitVec], base: Var, accept: Lit) -> Lit {
        let mut forbidden = Vec::new();
        for cube in cubes {
            if cube.iter().any(|l| l.var() == base && !l.polarity()) {
                continue;
            }
            forbidden.push(
                ts.rel
                    .new_and(cube.iter().copied().filter(|l| l.var() != base)),
            );
        }
        let bad = ts.rel.new_or(forbidden);
        ts.rel.new_and([!bad, !accept])
    }

    fn add_shoal(&mut self, cubes: Vec<LitVec>, source: Option<LitVec>) {
        let accept = self.ts.justice[0];
        let region = Self::region(&mut self.ts, &cubes, self.base_var, accept);
        self.shoals.push(region);
        self.ts.constraint.push(!region);
        let reach_region = Self::region(&mut self.rts, &cubes, self.base_var, accept);
        self.rts.constraint.push(!reach_region);

        if let Some(source) = source {
            // An accepting source is ranked immediately above the shoal
            // containing all of its successors, not inside that same shoal.
            let source_region = self.ts.rel.new_and(source.iter().copied().chain([accept]));
            self.shoals.push(source_region);
            self.ts.constraint.push(!source_region);
            let reach_source = self.rts.rel.new_and(source.into_iter().chain([accept]));
            self.rts.constraint.push(!reach_source);
        }
    }

    fn run_ic3(&mut self, ts: Transys) -> Reach {
        if self.ctrl.is_terminated()
            || self
                .started
                .is_some_and(|start| self.cfg.time_limit_hit(start))
        {
            return Reach::Unknown(McResult::Unknown(None));
        }
        let mut cfg = self.rcfg.clone();
        if let (Some(limit), Some(start)) = (self.cfg.time_limit, self.started) {
            cfg.time_limit = Some(limit.saturating_sub(start.elapsed().as_secs()));
        }
        let mut ic3 = IC3::new(cfg, ts.clone(), VarSymbols::new());
        ic3.set_ctrl(self.ctrl.clone());
        match ic3.check()[0] {
            McResult::UNSAT => Reach::Proven(ic3.invariant()),
            McResult::SAT(_) => {
                let mut cex = ic3.cex();
                // Full assignments are required for repeated-state detection
                // and for discharging all successors of an accepting state.
                cex.exact_state(&ts, true);
                Reach::Counterexample(cex)
            }
            other => Reach::Unknown(other),
        }
    }

    fn check_reach(&mut self, state: &LitVec) -> Reach {
        let mut rts = self.rts.clone();
        for &l in state {
            assert_ne!(l.var(), self.base_var);
            rts.init.insert(l.var(), Lit::constant(l.polarity()));
        }
        self.run_ic3(rts)
    }

    fn block(&mut self) -> Result<bool, McResult> {
        loop {
            debug!("rlive block at level {}", self.level());
            let state = self.trace.last().unwrap().as_litvec().clone();
            match self.check_reach(&state) {
                Reach::Proven(inv) => {
                    self.add_shoal(inv, Some(state));
                    self.trace.pop();
                    self.cex.pop();
                    return Ok(true);
                }
                Reach::Counterexample(cex) => {
                    if !self.add_trace(cex) || !self.block()? {
                        return Ok(false);
                    }
                }
                Reach::Unknown(result) => return Err(result),
            }
        }
    }

    /// Deterministically collect generalized Büchi observations. There is
    /// always an unseen component: completing a round clears every monitor.
    fn normalize(ts: &mut Transys) -> Vec<Var> {
        if ts.justice.len() == 1 {
            return Vec::new();
        }
        let justice = take(&mut ts.justice);
        let monitors: Vec<_> = justice.iter().map(|_| ts.new_var()).collect();
        let seen: Vec<_> = monitors
            .iter()
            .zip(justice)
            .map(|(&m, j)| ts.rel.new_or([m.lit(), j]))
            .collect();
        let accept = ts.rel.new_and(seen.iter().copied());
        for (&m, seen) in monitors.iter().zip(seen) {
            let next = ts.rel.new_and([seen, !accept]);
            ts.add_latch(m, Some(Lit::FALSE), next);
        }
        ts.justice.push(accept);
        monitors
    }

    pub fn new(cfg: RliveConfig, mut ts: Transys) -> Self {
        warn!("rlive is unstable, use with caution");
        cfg.validate(ts.num_prop());
        assert!(!ts.justice.is_empty(), "rlive requires a justice property");
        assert!(
            ts.bad.is_empty(),
            "rlive does not support mixed safety and liveness properties"
        );
        let monitors = Self::normalize(&mut ts);
        let proof_ts = ts.clone();
        // Normalization adds certificate state, so its variables must be part
        // of the restoration map before simplification renumbers the system.
        let mut rst = Restore::new(&ts);
        if cfg.preproc.preproc {
            ts.simplify(&mut rst);
        }
        // Reachability queries replace the initial states, which would drop reset functions
        // over inputs; as constraints on the initial step they stay in every query.
        let constraints = ts.constraint.len();
        ts.remove_gate_init(&mut rst);
        let init_constraints = LitVec::from(&ts.constraint[constraints..]);
        let base_var = ts.new_var();
        let mut rts = ts.clone();
        rts.init.clear();
        rts.add_latch(base_var, Some(Lit::FALSE), Lit::TRUE);
        rts.bad = take(&mut rts.justice);
        let initial_accept = rts.rel.new_imply(!base_var.lit(), rts.bad[0]);
        rts.constraint.push(initial_accept);
        rts.bad = LitVec::from(rts.rel.new_and([rts.bad[0], base_var.lit()]));
        let mut rcfg = IC3Config {
            base: cfg.base.clone(),
            pred_prop: false,
            ..Default::default()
        };
        rcfg.preproc.preproc = false;
        Self {
            base: EngineBase::new(1, cfg.base.clone()),
            cfg,
            ts,
            proof_ts,
            monitors,
            rcfg,
            rts,
            base_var,
            trace: Vec::new(),
            cex: Vec::new(),
            shoals: Vec::new(),
            rst,
            init_constraints,
            started: None,
            proven: false,
        }
    }

    fn check_inner(&mut self) -> McResult {
        loop {
            let mut ts = self.ts.clone();
            ts.bad = take(&mut ts.justice);
            match self.run_ic3(ts) {
                Reach::Proven(inv) => {
                    self.add_shoal(inv, None);
                    self.proven = true;
                    return McResult::UNSAT;
                }
                Reach::Counterexample(cex) => {
                    assert_eq!(self.level(), 0);
                    self.add_trace(cex);
                    match self.block() {
                        Ok(true) => (),
                        Ok(false) => return McResult::SAT(0),
                        Err(result) => return result,
                    }
                }
                Reach::Unknown(result) => return result,
            }
        }
    }

    pub fn proof(&mut self) -> BlProof {
        assert!(
            self.proven,
            "liveness proof requested before successful checking"
        );
        let mut proof = self.proof_ts.clone();
        let mut restore = self.rst.bvmap.clone();
        if let Some(iv) = self.rst.init_var() {
            restore.insert(iv, proof.add_init_var());
        }
        let mut init_constraints = Vec::new();
        for &c in &self.init_constraints {
            proof.rel.migrate(&self.ts.rel, c.var(), &mut restore);
            init_constraints.push(restore.lit_map(c).unwrap());
        }
        let mut regions = Vec::new();
        for &s in &self.shoals {
            proof.rel.migrate(&self.ts.rel, s.var(), &mut restore);
            regions.push(restore.lit_map(s).unwrap());
        }
        let invariant = proof.rel.new_or(regions.iter().copied());
        proof.bad = LitVec::from(!invariant);
        // The regions hold under the constraints that replace reset functions. As witness
        // constraints they would have to follow from the model's for an unmapped init latch, so
        // they are part of the invariant, which they keep: the init latch is false after reset.
        proof.bad.extend(init_constraints.into_iter().map(|c| !c));
        let all_seen = proof.rel.new_and(self.monitors.iter().map(|v| v.lit()));
        if !self.monitors.is_empty() {
            proof.bad.push(all_seen);
        }
        for cube in self.rst.eq_invariant() {
            proof.bad.push(proof.rel.new_and(cube));
        }

        // Fresh inputs represent an arbitrary comparison state. Certifaiger
        // replaces them through the intervention map when checking the rank.
        let leaves: Vec<_> = proof.input().chain(proof.latch()).collect();
        let live = BlLivenessProof::intervene(&mut proof, leaves);
        let mut next_map = VarVMap::new();
        next_map.insert(Var::CONST, Var::CONST);
        for &(current, next) in &live.interventions {
            next_map.insert(current, next);
        }
        let current_rel = proof.rel.clone();
        let mut prefix = Lit::FALSE;
        let mut next_prefix = Lit::FALSE;
        let mut decrease = Lit::FALSE;
        let mut increase = Lit::FALSE;
        for region in regions {
            proof.rel.migrate(&current_rel, region.var(), &mut next_map);
            let next_region = next_map.lit_map(region).unwrap();
            prefix = proof.rel.new_or([prefix, region]);
            next_prefix = proof.rel.new_or([next_prefix, next_region]);
            let lower = proof.rel.new_and([!prefix, next_prefix]);
            decrease = proof.rel.new_or([decrease, lower]);
            let higher = proof.rel.new_and([prefix, !next_prefix]);
            increase = proof.rel.new_or([increase, higher]);
        }
        if self.monitors.is_empty() {
            proof.justice = LitVec::from(decrease);
        } else {
            // Within one shoal, accumulating seen bits decreases the second
            // rank component. A completed round strictly decreases the first.
            let same_shoal = proof.rel.new_and([!decrease, !increase]);
            let mut same_prefix = Lit::TRUE;
            let mut more_seen = Lit::FALSE;
            for &m in &self.monitors {
                let current = m.lit();
                let next = next_map.lit_map(current).unwrap();
                let progress = proof.rel.new_and([same_prefix, !current, next]);
                more_seen = proof.rel.new_or([more_seen, progress]);
                let equal = proof.rel.new_xnor(current, next);
                same_prefix = proof.rel.new_and([same_prefix, equal]);
            }
            let progress = proof.rel.new_and([same_shoal, more_seen]);
            let strict = proof.rel.new_or([decrease, progress]);
            let mut earlier_seen = Lit::TRUE;
            proof.justice.clear();
            for &m in &self.monitors {
                let first_unseen = proof.rel.new_and([earlier_seen, !m.lit()]);
                proof
                    .justice
                    .push(proof.rel.new_or([strict, !first_unseen]));
                earlier_seen = proof.rel.new_and([earlier_seen, m.lit()]);
            }
        }
        BlProof {
            liveness: Some(live),
            ..BlProof::new(proof)
        }
    }

    pub fn cex(&mut self) -> BlCex {
        let iv = self.rst.init_var();
        BlCex::concat(self.cex.clone()).filter_map(|l| {
            (iv != Some(l.var()))
                .then(|| self.rst.try_restore(l))
                .flatten()
        })
    }
}

impl Engine for Rlive {
    fn check(&mut self) -> MpMcResult {
        self.tracer.trace_state(0, McState::Running(None));
        self.started = Some(Instant::now());
        let result = self.check_inner();
        self.set_result(0, result);
        if self.tracer.need_cert() && !result.is_unknown() {
            let cert = match result {
                McResult::UNSAT => McBlCertificate::UNSAT(self.proof()),
                _ => McBlCertificate::SAT(self.cex()),
            };
            self.tracer.trace_cert(&McCertificate::Bl(cert));
        }
        self.finish_checking()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    fn constant_false(time_limit: Option<u64>) -> Rlive {
        let mut ts = Transys::default();
        ts.justice.push(Lit::FALSE);
        Rlive::new(
            RliveConfig {
                base: EngineConfigBase {
                    time_limit,
                    ..EngineConfigBase::default()
                },
                preproc: PreprocConfig {
                    preproc: false,
                    ..PreprocConfig::default()
                },
            },
            ts,
        )
    }

    #[test]
    fn time_limit_does_not_produce_a_proof() {
        let mut engine = constant_false(Some(0));
        assert!(matches!(engine.check()[0], McResult::Unknown(None)));
        assert!(catch_unwind(AssertUnwindSafe(|| engine.proof())).is_err());
    }

    #[test]
    fn termination_does_not_produce_a_proof() {
        let mut engine = constant_false(None);
        engine.get_ctrl().terminate();
        assert!(matches!(engine.check()[0], McResult::Unknown(None)));
        assert!(catch_unwind(AssertUnwindSafe(|| engine.proof())).is_err());
    }
}
