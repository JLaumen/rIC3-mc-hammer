//! Certifying generalized safety and liveness through finite acceptance budgets.
//!
//! Each justice group has a cyclic acceptance monitor and a finite number of
//! remaining rounds. IC3 proves their combined safety property. A common
//! lexicographic rank supplies the component-wise liveness certificate, including
//! fairness signals shared by several justice groups. This construction follows
//! Voiraig's `multi` branch (`src/general.cpp`).

// Portions adapted from Voiraig, distributed under the following MIT license:
// Copyright (c) 2024- Nils Froleyks KU Leuven, Begium
// Copyright (c) 2024-2025 Emily Yu Institute of Science and Technology Austria
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in all
// copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
// SOFTWARE.

use crate::{
    BlCex, Engine, EngineBase, McBlCertificate, McCertificate, McResult, McState, MpMcResult,
    config::{EngineConfigBase, PreprocConfig},
    ic3::{IC3, IC3Config},
    transys::{
        Transys, TransysIf,
        certify::{BlLivenessProof, BlProof},
    },
};
use clap::Args;
use derive_more::{Deref, DerefMut};
use giputils::hash::GHashMap;
use log::info;
use logicrs::{Lit, LitVec, Var, VarSymbols, satif::Satif};
use serde::{Deserialize, Serialize};
use std::time::Instant;

#[derive(Args, Clone, Debug, Default, Serialize, Deserialize, Deref, DerefMut)]
pub struct GeneralConfig {
    #[deref]
    #[deref_mut]
    #[command(flatten)]
    pub base: EngineConfigBase,
    #[command(flatten)]
    pub preproc: PreprocConfig,
    /// Maximum acceptance budget; an inconclusive final budget returns UNKNOWN.
    #[arg(long)]
    pub max_budget: Option<usize>,
}

struct Monitor {
    signals: Vec<Lit>,
    phases: Vec<Var>,
    lives: Vec<Var>,
}

struct Reduction {
    ts: Transys,
    monitors: Vec<Monitor>,
    rank: Vec<Var>,
}

enum Decision {
    Proof(BlProof),
    Cex(BlCex),
}

#[derive(Deref, DerefMut)]
pub struct General {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    cfg: GeneralConfig,
    ts: Transys,
    justice_sizes: Vec<usize>,
    fairness_size: usize,
    started: Option<Instant>,
}

impl General {
    /// `ts.justice` consists of the justice groups in order, then global fairness.
    pub fn new(
        cfg: GeneralConfig,
        ts: Transys,
        justice_sizes: Vec<usize>,
        fairness_size: usize,
    ) -> Self {
        assert_eq!(
            ts.justice.len(),
            justice_sizes.iter().sum::<usize>() + fairness_size,
            "generalized acceptance layout does not match the transition system"
        );
        assert!(
            cfg.prop.is_empty(),
            "general checks all properties together"
        );
        Self {
            base: EngineBase::new(1, cfg.base.clone()),
            cfg,
            ts,
            justice_sizes,
            fairness_size,
            started: None,
        }
    }

    fn interrupted(&self) -> bool {
        self.ctrl.is_terminated() || self.started.is_some_and(|s| self.cfg.time_limit_hit(s))
    }

    fn reduce(&self, budget: usize) -> Reduction {
        let mut ts = self.ts.clone();
        ts.justice.clear();
        let fairness_start = self.justice_sizes.iter().sum::<usize>();
        let fairness = &self.ts.justice[fairness_start..];
        let mut monitors = Vec::new();
        let mut rank = Vec::new();
        let mut offset = 0;
        for &size in &self.justice_sizes {
            let mut signals = fairness.to_vec();
            signals.extend_from_slice(&self.ts.justice[offset..offset + size]);
            offset += size;
            let lives: Vec<_> = (0..budget).map(|_| ts.new_var()).collect();
            let phases: Vec<_> = if signals.len() > 1 {
                signals.iter().map(|_| ts.new_var()).collect()
            } else {
                Vec::new()
            };
            rank.extend(lives.iter().copied());
            rank.extend(phases.iter().copied());
            let mut complete = signals.last().copied().unwrap_or(Lit::TRUE);
            if !phases.is_empty() {
                let mut selected = Lit::FALSE;
                let mut multiple = Lit::FALSE;
                for &phase in &phases {
                    let duplicate = ts.rel.new_and([selected, phase.lit()]);
                    multiple = ts.rel.new_or([multiple, duplicate]);
                    selected = ts.rel.new_or([selected, phase.lit()]);
                }
                // Prove one-hot validity instead of assuming it in the witness.
                ts.bad.push(ts.rel.new_or([!selected, multiple]));
                complete = ts.rel.new_and([phases.last().unwrap().lit(), complete]);
                for (i, &phase) in phases.iter().enumerate() {
                    let previous = if i == 0 { phases.len() - 1 } else { i - 1 };
                    let wait = ts.rel.new_and([phase.lit(), !signals[i]]);
                    let enter = ts.rel.new_and([phases[previous].lit(), signals[previous]]);
                    let next = ts.rel.new_or([wait, enter]);
                    ts.add_latch(phase, Some(Lit::constant(i == 0)), next);
                }
            }
            for (i, &life) in lives.iter().enumerate() {
                let previous = if i == 0 {
                    Lit::FALSE
                } else {
                    lives[i - 1].lit()
                };
                let retain = ts.rel.new_or([!complete, previous]);
                let next = ts.rel.new_and([life.lit(), retain]);
                ts.add_latch(life, Some(Lit::TRUE), next);
            }
            let exhausted = lives.last().map_or(Lit::TRUE, |l| !l.lit());
            ts.bad.push(ts.rel.new_and([exhausted, complete]));
            monitors.push(Monitor {
                signals,
                phases,
                lives,
            });
        }
        // A property-free input is trivially safe; IC3 still needs a bad literal.
        if ts.bad.is_empty() {
            ts.bad.push(Lit::FALSE);
        }
        // IC3 checks one property: their disjunction.
        ts.compress_bads();
        Reduction { ts, monitors, rank }
    }

    fn rank_certificate(&self, mut proof: BlProof, reduction: &Reduction) -> BlProof {
        if self.justice_sizes.is_empty() {
            return proof;
        }
        // Explicit target inputs avoid aliasing shared or constant next functions.
        // Only rank latches need intervention: no ranking formula uses next inputs.
        let live = BlLivenessProof::intervene(&mut proof, reduction.rank.iter().copied());
        let target: GHashMap<_, _> = live.interventions.iter().copied().collect();
        let mut less = Lit::FALSE;
        let mut equal = Lit::TRUE;
        for &bit in &reduction.rank {
            let next = target[&bit].lit();
            let smaller = proof.rel.new_and([equal, !bit.lit(), next]);
            less = proof.rel.new_or([less, smaller]);
            let same = proof.rel.new_xnor(bit.lit(), next);
            equal = proof.rel.new_and([equal, same]);
        }
        let mut fair_selected = vec![Lit::FALSE; self.fairness_size];
        let mut justice_selected = Vec::new();
        for monitor in &reduction.monitors {
            debug_assert!(monitor.lives.iter().all(|v| reduction.rank.contains(v)));
            for i in 0..monitor.signals.len() {
                let selected = monitor.phases.get(i).map_or(Lit::TRUE, |p| p.lit());
                if i < self.fairness_size {
                    fair_selected[i] = proof.rel.new_or([fair_selected[i], selected]);
                } else {
                    justice_selected.push(selected);
                }
            }
        }
        proof.justice.clear();
        for selected in justice_selected.into_iter().chain(fair_selected) {
            let unchanged = proof.rel.new_and([equal, selected]);
            let predicate = proof.rel.new_or([less, unchanged]);
            // Certifaiger interprets the negation of each AIGER acceptance literal.
            proof.justice.push(!predicate);
        }
        proof.liveness = Some(live);
        proof
    }

    /// Find an original safety violation or a concrete accepting lasso. The
    /// boundary successor is computed from the final constraint-valid input,
    /// so even a one-frame self-loop is found without inventing a final input.
    /// Its property is the violated bad property, or the bad properties
    /// followed by the violated justice property.
    fn original_counterexample(&self, candidate: &BlCex) -> Option<BlCex> {
        let mut solver = cadical::CaDiCaL::new();
        self.ts.load_trans(&mut solver, true);
        let mut visited: GHashMap<Vec<bool>, usize> = GHashMap::default();
        let mut last_seen = vec![None; self.ts.justice.len()];
        let fairness_start = self.justice_sizes.iter().sum::<usize>();
        let mut trace = BlCex::new();
        for t in 0..candidate.len() {
            if self.interrupted() {
                return None;
            }
            let state: LitVec = candidate.state[t]
                .iter()
                .copied()
                .filter(|l| self.ts.is_latch(l.var()))
                .collect();
            let input: LitVec = candidate.input[t]
                .iter()
                .copied()
                .filter(|l| self.ts.input.contains(&l.var()))
                .collect();
            let assumptions: Vec<_> = state.iter().chain(input.iter()).copied().collect();
            assert!(
                solver.solve(&assumptions),
                "invalid original-model projection"
            );
            let state_key = self
                .ts
                .latch()
                .map(|l| solver.sat_value(l.lit()).unwrap())
                .collect();
            visited.entry(state_key).or_insert(t);
            trace.state.push(state);
            trace.input.push(input);
            for (i, &bad) in self.ts.bad.iter().enumerate() {
                if solver.sat_value(bad).unwrap() {
                    trace.prop = i;
                    return Some(trace);
                }
            }
            for (i, &signal) in self.ts.justice.iter().enumerate() {
                if solver.sat_value(signal).unwrap() {
                    last_seen[i] = Some(t);
                }
            }
            let next: Vec<_> = self
                .ts
                .latch()
                .map(|l| solver.sat_value(self.ts.next(l.lit())).unwrap())
                .collect();
            if let Some(&start) = visited.get(&next) {
                let fair = last_seen[fairness_start..]
                    .iter()
                    .all(|seen| seen.is_some_and(|seen| seen >= start));
                if fair {
                    let mut offset = 0;
                    for (j, &size) in self.justice_sizes.iter().enumerate() {
                        if last_seen[offset..offset + size]
                            .iter()
                            .all(|seen| seen.is_some_and(|seen| seen >= start))
                        {
                            trace.prop = self.ts.bad.len() + j;
                            return Some(trace);
                        }
                        offset += size;
                    }
                }
            }
        }
        None
    }

    fn check_inner(&mut self) -> Option<Decision> {
        let mut budget = 0;
        loop {
            if self.interrupted() {
                return None;
            }
            info!("generalized acceptance budget {budget}");
            let reduction = self.reduce(budget);
            if self.interrupted() {
                return None;
            }
            let mut cfg = IC3Config::default();
            cfg.base = self.cfg.base.clone();
            cfg.preproc = self.cfg.preproc.clone();
            cfg.pred_prop = false;
            if let (Some(limit), Some(start)) = (cfg.time_limit, self.started) {
                cfg.time_limit = Some(limit.saturating_sub(start.elapsed().as_secs()));
            }
            let mut ic3 = IC3::new(cfg, reduction.ts.clone(), VarSymbols::new());
            ic3.set_ctrl(self.ctrl.clone());
            let result = ic3.check()[0];
            if self.interrupted() {
                return None;
            }
            match result {
                McResult::UNSAT => {
                    let proof = self.rank_certificate(ic3.proof(), &reduction);
                    if self.interrupted() {
                        return None;
                    }
                    return Some(Decision::Proof(proof));
                }
                McResult::SAT(_) => {
                    let mut candidate = ic3.cex();
                    candidate.exact_state(&reduction.ts, true);
                    if let Some(trace) = self.original_counterexample(&candidate) {
                        return Some(Decision::Cex(trace));
                    }
                }
                McResult::Unknown(_) => return None,
            }
            if self.interrupted() || self.cfg.max_budget.is_some_and(|max| budget >= max) {
                return None;
            }
            let next = if budget == 0 {
                Some(1)
            } else {
                budget.checked_mul(2)
            };
            let next = next?;
            budget = self.cfg.max_budget.map_or(next, |max| next.min(max));
        }
    }
}

impl Engine for General {
    fn check(&mut self) -> MpMcResult {
        self.tracer.trace_state(0, McState::Running(None));
        self.started = Some(Instant::now());
        let (result, cert) = match self.check_inner() {
            Some(Decision::Proof(proof)) => (McResult::UNSAT, McBlCertificate::UNSAT(proof)),
            Some(Decision::Cex(cex)) => (McResult::SAT(cex.len() - 1), McBlCertificate::SAT(cex)),
            None => return self.finish_checking(),
        };
        self.set_result(0, result);
        if self.tracer.need_cert() {
            self.tracer.trace_cert(&McCertificate::Bl(cert));
        }
        self.finish_checking()
    }
}
