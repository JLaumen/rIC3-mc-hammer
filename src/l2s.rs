//! Liveness-to-safety checking and invariant-based liveness certificates.
//!
//! See `docs/constructions.md` for the reduction and certificate obligations.

use crate::{
    BlCex, Engine, EngineBase, McBlCertificate, McCertificate, McResult, McState, MpMcResult,
    config::{EngineConfigBase, PreprocConfig},
    ic3::{IC3, IC3Config},
    transys::{
        Transys, TransysIf,
        certify::{BlLivenessProof, BlProof, Restore},
    },
    ui::UiRenderer,
};
use clap::Args;
use derive_more::{Deref, DerefMut};
use giputils::hash::GHashMap;
use logicrs::{Lit, LitVec, Var, VarSymbols};
use serde::{Deserialize, Serialize};
use std::mem::take;

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct L2SConfig {
    #[deref]
    #[deref_mut]
    #[command(flatten)]
    pub base: EngineConfigBase,

    #[command(flatten)]
    pub preproc: PreprocConfig,
}

#[derive(Deref, DerefMut)]
pub struct L2S {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    inner: IC3,
    /// Original transitions, with deterministic acceptance and constraint monitors.
    proof_ts: Transys,
    rst: Restore,
    /// Reduced-query latch -> original witness latch, before snapshotting.
    current: Vec<(Var, Var)>,
    /// Reduced-query snapshot latch -> original witness latch.
    snapshot: Vec<(Var, Var)>,
    stored: Var,
    monitors: Vec<Var>,
    active: Option<Var>,
}

impl L2S {
    /// Count progress towards completing a generalized Büchi round. On a
    /// non-progress edge the first unseen component stays unchanged. This is
    /// essential for Certifaiger's component-wise Consistent obligation.
    fn normalize(ts: &mut Transys) -> Vec<Var> {
        if ts.justice.len() == 1 {
            return Vec::new();
        }
        let justice = take(&mut ts.justice);
        let monitors: Vec<_> = justice.iter().map(|_| ts.new_var()).collect();
        let mut prefix = Lit::TRUE;
        let mut progress = Vec::new();
        let mut seen = Vec::new();
        for (&m, &j) in monitors.iter().zip(justice.iter()) {
            progress.push(ts.rel.new_and([prefix, !m.lit(), j]));
            prefix = ts.rel.new_and([prefix, m.lit()]);
            seen.push(ts.rel.new_or([m.lit(), j]));
        }
        let complete = ts.rel.new_and(seen.iter().copied());
        for (&m, seen) in monitors.iter().zip(seen) {
            let next = ts.rel.new_and([seen, !complete]);
            ts.add_latch(m, Some(Lit::FALSE), next);
        }
        ts.justice.push(ts.rel.new_or(progress));
        monitors
    }

    pub fn new(cfg: L2SConfig, mut ts: Transys) -> Self {
        cfg.base.validate::<Self>(ts.num_prop());
        assert!(!ts.justice.is_empty(), "l2s requires a justice property");
        assert!(
            ts.bad.is_empty(),
            "l2s does not support mixed safety and liveness properties"
        );
        let monitors = Self::normalize(&mut ts);
        // Make the safety query total, including successors that have no legal
        // next input. Once a constraint fails, acceptance is disabled forever.
        // The witness still uses the original constraints and requires active.
        let active = if ts.constraint.is_empty() {
            None
        } else {
            let active = ts.new_var();
            let legal = ts.rel.new_and(ts.constraint.iter().copied());
            let next = ts.rel.new_and([active.lit(), legal]);
            ts.add_latch(active, Some(Lit::TRUE), next);
            ts.justice[0] = ts.rel.new_and([next, ts.justice[0]]);
            Some(active)
        };
        let proof_ts = ts.clone();
        let mut rst = Restore::new(&ts);
        ts.constraint.clear();
        if cfg.preproc.preproc {
            ts.simplify(&mut rst);
        }
        let current: Vec<_> = ts.latch().map(|v| (v, rst.restore_var(v))).collect();
        let store = ts.new_var();
        ts.add_input(store);
        let mut snapshot = Vec::new();
        let mut closes = Vec::new();
        for &(v, original) in &current {
            let saved = ts.new_var();
            let next = ts.rel.new_ite(store.lit(), v.lit(), saved.lit());
            ts.add_latch(saved, Some(Lit::FALSE), next);
            snapshot.push((saved, original));
            closes.push(ts.rel.new_xnor(ts.next(v.lit()), saved.lit()));
        }
        let stored = ts.new_var();
        let stored_next = ts.rel.new_or([stored.lit(), store.lit()]);
        ts.add_latch(stored, Some(Lit::FALSE), stored_next);
        closes.extend([stored.lit(), ts.justice[0]]);
        ts.bad = LitVec::from(ts.rel.new_and(closes));
        ts.justice.clear();
        let mut inner_cfg = IC3Config {
            base: cfg.base.clone(),
            pred_prop: false,
            ..Default::default()
        };
        // The proof conversion substitutes state-only invariant cubes. Keep
        // predicate-property latches and internal-signal lemmas out of them.
        inner_cfg.preproc.preproc = false;
        let base = EngineBase::new(1, cfg.base);
        let mut inner = IC3::new(inner_cfg, ts, VarSymbols::new());
        inner.set_ctrl(base.ctrl.clone());
        Self {
            base,
            inner,
            proof_ts,
            rst,
            current,
            snapshot,
            stored,
            monitors,
            active,
        }
    }

    fn forbidden(ts: &mut Transys, cubes: &[LitVec], map: &GHashMap<Var, Lit>) -> Lit {
        let terms: Vec<_> = cubes
            .iter()
            .map(|cube| {
                ts.rel
                    .new_and(cube.iter().map(|l| map[&l.var()].not_if(!l.polarity())))
            })
            .collect();
        ts.rel.new_or(terms)
    }

    pub fn proof(&mut self) -> BlProof {
        let cubes = self.inner.invariant();
        let mut proof = self.proof_ts.clone();
        // If I = !D is the safety invariant, the liveness invariant is
        // I(F(s), s, stored=1), and its relation is I(s, t, stored=1).
        // IC3::proof() additionally contains the bad signal and assumptions;
        // only the state-only cubes from IC3::invariant() belong here.
        let mut step = GHashMap::default();
        step.insert(Var::CONST, Lit::FALSE);
        step.insert(self.stored, Lit::TRUE);
        for &(v, original) in &self.current {
            step.insert(v, proof.next(original.lit()));
        }
        for &(v, original) in &self.snapshot {
            step.insert(v, original.lit());
        }
        proof.bad = LitVec::from(Self::forbidden(&mut proof, &cubes, &step));
        if let Some(active) = self.active {
            proof.bad.push(!active.lit());
        }
        if !self.monitors.is_empty() {
            proof
                .bad
                .push(proof.rel.new_and(self.monitors.iter().map(|v| v.lit())));
        }
        for cube in self.rst.eq_invariant() {
            proof.bad.push(proof.rel.new_and(cube));
        }

        let leaves: Vec<_> = proof.input().chain(proof.latch()).collect();
        let live = BlLivenessProof::intervene(&mut proof, leaves);
        let targets: GHashMap<_, _> = live.interventions.iter().copied().collect();
        let mut pair = GHashMap::default();
        pair.insert(Var::CONST, Lit::FALSE);
        pair.insert(self.stored, Lit::TRUE);
        for &(v, original) in &self.current {
            pair.insert(v, original.lit());
        }
        for &(v, original) in &self.snapshot {
            pair.insert(v, targets[&original].lit());
        }
        let rank = Self::forbidden(&mut proof, &cubes, &pair);
        proof.justice.clear();
        if self.monitors.is_empty() {
            proof.justice.push(rank);
        } else {
            let mut prefix = Lit::TRUE;
            for &m in &self.monitors {
                let first = proof.rel.new_and([prefix, !m.lit()]);
                proof.justice.push(proof.rel.new_or([rank, !first]));
                prefix = proof.rel.new_and([prefix, m.lit()]);
            }
        }
        BlProof {
            liveness: Some(live),
            ..BlProof::new(proof)
        }
    }

    pub fn cex(&mut self) -> BlCex {
        let mut cex = self.inner.cex().filter_map(|l| self.rst.try_restore(l));
        for state in &mut cex.state {
            *state = self.rst.restore_eq_state(state);
        }
        cex
    }
}

impl Engine for L2S {
    fn check(&mut self) -> MpMcResult {
        self.tracer.trace_state(0, McState::Running(None));
        let result = self.inner.check()[0];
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

    fn set_ui(&mut self, renderer: UiRenderer) {
        self.inner.set_ui(renderer);
    }

    fn statistic(&mut self) {
        self.inner.statistic();
    }
}
