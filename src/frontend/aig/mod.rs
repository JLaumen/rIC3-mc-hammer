use super::Frontend;
use crate::{
    McBlCertificate,
    transys::{Transys, TransysIf},
};
use aig::Aig;
use giputils::{
    gvec::Gvec,
    hash::{GHashMap, GHashSet},
};
use log::{debug, error, warn};
use logicrs::{Lit, LitVec, Var, VarSymbols};
use std::{
    fmt::{self, Display},
    path::Path,
    process::Command,
};

impl Transys {
    pub fn from_aig(aig: &Aig, compact: bool) -> Transys {
        let input: Vec<Var> = aig.inputs.clone();
        let mut latch = Vec::new();
        let mut next = GHashMap::new();
        let mut init = GHashMap::new();
        for l in aig.latchs.iter() {
            let lv = l.input;
            latch.push(lv);
            next.insert(lv, l.next);
            if let Some(i) = l.init {
                init.insert(lv, i);
            }
        }
        let bad = aig.bads.iter().copied().collect();
        let constraint: LitVec = aig.constraints.iter().copied().collect();
        // All justice groups in order, then the fairness signals; `general` receives the
        // group sizes separately.
        let mut justice: LitVec = aig.justice.iter().flatten().copied().collect();
        justice.extend(aig.fairness.iter().copied());
        let rel = aig.cnf(compact);
        Transys {
            input,
            latch,
            next,
            init,
            bad,
            constraint,
            justice,
            rel,
        }
    }

    fn from_aig_compact(aig: &Aig) -> (Transys, Gvec<Var>) {
        let (rel, map) = aig.cnf_compact();
        let map_var = |v: Var| {
            let mapped = map[*v];
            assert!(v.is_constant() || !mapped.is_constant());
            mapped
        };
        let map_lit = |e: Lit| e.map_var(map_var);
        let input = aig.inputs.iter().copied().map(map_var).collect();
        let mut latch = Vec::with_capacity(aig.latchs.len());
        let mut next = GHashMap::new();
        let mut init = GHashMap::new();
        for l in &aig.latchs {
            let v = map_var(l.input);
            latch.push(v);
            next.insert(v, map_lit(l.next));
            if let Some(i) = l.init {
                init.insert(v, map_lit(i));
            }
        }
        let bad = aig.bads.iter().copied().map(map_lit).collect();
        let constraint = aig.constraints.iter().copied().map(map_lit).collect();
        let mut justice: LitVec = aig.justice.iter().flatten().copied().map(map_lit).collect();
        justice.extend(aig.fairness.iter().copied().map(map_lit));
        (
            Transys {
                input,
                latch,
                next,
                init,
                bad,
                constraint,
                justice,
                rel,
            },
            map,
        )
    }
}

pub struct AigFrontend {
    model: Aig,
    ts: Transys,
    ts_symbols: VarSymbols,
    original_vars: Vec<Var>,
    justice_sizes: Vec<usize>,
    fairness_size: usize,
}

/// A Certifaiger witness with its `MAPPING` and `INTERVENTION` comments, written even when
/// empty: without them Certifaiger guesses a positional mapping, and interventions from the
/// next-state functions.
struct LivenessWitness {
    aig: Aig,
    mapping: Vec<(Var, Var)>,
    interventions: Vec<(Var, Var)>,
}

impl Display for LivenessWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}c\nMAPPING {}\n", self.aig, self.mapping.len())?;
        for (witness, model) in &self.mapping {
            writeln!(f, "{} {}", **witness * 2, **model * 2)?;
        }
        writeln!(f, "INTERVENTION {}", self.interventions.len())?;
        for (current, target) in &self.interventions {
            writeln!(f, "{} {}", **current * 2, **target * 2)?;
        }
        Ok(())
    }
}

impl AigFrontend {
    pub fn new(aig: Aig) -> Self {
        assert!(
            aig.justice.len() <= 1,
            "multiple justice properties require the general engine"
        );
        Self::with_general(aig, false)
    }

    /// Keeps every safety and justice property, for the `general` engine.
    pub fn new_general(aig: Aig) -> Self {
        Self::with_general(aig, true)
    }

    fn with_general(mut aig: Aig, general: bool) -> Self {
        let justice_sizes = aig.justice.iter().map(Vec::len).collect();
        let fairness_size = aig.fairness.len();
        let model = aig.clone();
        if !aig.outputs.is_empty() {
            if aig.bads.is_empty() && aig.justice.is_empty() {
                aig.bads = std::mem::take(&mut aig.outputs);
                warn!(
                    "property not found, moved {} outputs to bad properties",
                    aig.bads.len()
                );
            } else {
                warn!("outputs in aiger are ignored");
                aig.outputs.clear();
            }
        } else if aig.bads.is_empty() && aig.justice.is_empty() {
            warn!("empty property in aiger");
            aig.bads.push(Lit::constant(false));
        }
        if !aig.justice.is_empty() {
            assert!(
                general || aig.bads.is_empty(),
                "mixed safety and liveness properties require the general engine"
            );
            // An empty generalized Büchi set accepts every infinite run.
            // Keep a marker so the transition system remains a liveness model.
            if !general && aig.justice[0].is_empty() && aig.fairness.is_empty() {
                aig.justice[0].push(Lit::TRUE);
            }
        } else if !aig.fairness.is_empty() {
            warn!("fairness constraints are ignored when solving the safety property");
            aig.fairness.clear();
        }
        aig.comb_simplify();
        let (aig, coi_map) = aig.coi_simplify();
        let (ts, map) = Transys::from_aig_compact(&aig);
        let ts_symbols = VarSymbols::new();
        let mut original_vars = vec![Var::CONST; ts.rel.num_var()];
        for (original, &refined) in coi_map.iter().enumerate() {
            if !refined.is_none() {
                let new = map[*refined];
                if !new.is_constant() {
                    original_vars[usize::from(new)] = Var::new(original);
                }
            }
        }
        Self {
            model,
            ts,
            ts_symbols,
            original_vars,
            justice_sizes,
            fairness_size,
        }
    }

    /// The certificate's circuit: the model's inputs, latches, and gates as read, so that a
    /// checker hashing gates merges this copy of the model logic with the model, then the
    /// proof's own inputs, latches, and gates over them. Also returns the literal of each proof
    /// variable: a variable of the frontend's system is the model node it was made from, which
    /// computes the same function.
    fn certificate_aig(&self, proof: &Transys) -> (Aig, GHashMap<Var, Lit>) {
        let model = &self.model;
        let own = |v: &&Var| **v > self.ts.max_var();
        let mut aig = Aig::new();
        let mut node: Gvec<Lit> = Gvec::from(vec![Lit::FALSE; model.num_nodes() as usize]);
        let mut map = GHashMap::new();
        for &i in &model.inputs {
            node[*i] = aig.new_input().lit();
        }
        for &i in proof.input.iter().filter(own) {
            map.insert(i, aig.new_input().lit());
        }
        for l in &model.latchs {
            node[*l.input] = aig.new_leaf_node().lit();
        }
        for &l in proof.latch.iter().filter(own) {
            map.insert(l, aig.new_leaf_node().lit());
        }
        let model_lit = |node: &Gvec<Lit>, l: Lit| node[*l.var()].not_if(!l.polarity());
        for i in model.nodes_range() {
            if model.nodes[i].is_and() {
                let (a, b) = model.nodes[i].fanin();
                node[i] = aig.trivial_new_and_node(model_lit(&node, a), model_lit(&node, b));
            }
        }
        map.insert(Var::CONST, Lit::FALSE);
        for (v, &original) in self.original_vars.iter().enumerate().skip(1) {
            map.insert(Var::new(v), node[*original]);
        }
        for (v, rel) in proof.rel.iter() {
            if v > self.ts.max_var() && proof.rel.has_rel(v) {
                let mut r = Vec::new();
                for rel in rel {
                    let last = rel.last();
                    assert!(last.var() == v);
                    if last.polarity() {
                        let mut rel = !rel;
                        rel.pop();
                        r.push(aig.trivial_new_ands_node(
                            rel.iter().map(|l| map[&l.var()].not_if(!l.polarity())),
                        ));
                    }
                }
                let n = aig.trivial_new_ors_node(r);
                assert!(map.insert(v, n).is_none());
            }
        }
        let map_lit = |l: Lit| map[&l.var()].not_if(!l.polarity());
        for l in &model.latchs {
            let init = l.init.map(|i| model_lit(&node, i));
            aig.add_latch(node[*l.input].var(), model_lit(&node, l.next), init);
        }
        for &l in proof.latch.iter().filter(own) {
            let init = proof.init.get(&l).map(|&i| map_lit(i));
            aig.add_latch(map[&l].var(), map_lit(proof.next[&l]), init);
        }
        aig.bads = proof.bad.iter().map(|&b| map_lit(b)).collect();
        aig.constraints = proof.constraint().map(map_lit).collect();
        if !proof.justice.is_empty() {
            aig.justice = vec![proof.justice.iter().map(|&j| map_lit(j)).collect()];
        }
        (aig, map)
    }

    pub fn is_safety(&self) -> bool {
        self.justice_sizes.is_empty()
    }

    /// The number of signals of each justice property, in order.
    pub fn justice_sizes(&self) -> Vec<usize> {
        self.justice_sizes.clone()
    }

    /// The number of fairness signals, which only liveness properties use.
    pub fn fairness_size(&self) -> usize {
        if self.is_safety() {
            0
        } else {
            self.fairness_size
        }
    }
}

impl Frontend for AigFrontend {
    fn ts(&mut self) -> (Transys, VarSymbols) {
        (self.ts.clone(), self.ts_symbols.clone())
    }

    fn validate_bl_proof(&self) -> anyhow::Result<()> {
        if self.justice_sizes.contains(&0) && self.fairness_size == 0 {
            anyhow::bail!(
                "cannot output a liveness proof for an empty justice group without fairness: \
                 Certifaiger has no ranking slots for this shape; replace the empty justice \
                 group with one constant-true component (AIGER literal 1), then use that \
                 normalized model for both checking and certificate verification"
            );
        }
        Ok(())
    }

    fn bl_certificate(&mut self, cert: McBlCertificate) -> Box<dyn Display> {
        match cert {
            McBlCertificate::UNSAT(proof) => {
                assert!(
                    self.is_safety() || proof.liveness.is_some(),
                    "the selected engine did not produce a liveness ranking certificate"
                );
                let (mut certifaiger, witness_lits) = self.certificate_aig(&proof.proof);
                let inputs = certifaiger.inputs.iter().zip(&self.model.inputs);
                let latches = certifaiger.latchs.iter().zip(&self.model.latchs);
                let mapping: Vec<_> = inputs
                    .map(|(&w, &m)| (w, m))
                    .chain(latches.map(|(w, m)| (w.input, m.input)))
                    .collect();
                for &(w, m) in &mapping {
                    certifaiger.set_symbol(w, &format!("= {}", *m * 2));
                }
                let interventions = match proof.liveness {
                    Some(live) => {
                        assert!(!self.is_safety(), "liveness proof for safety model");
                        // One component per justice signal in group order, then the fairness ones.
                        let mut components = certifaiger.justice.pop().unwrap().into_iter();
                        let size: usize = self.justice_sizes.iter().sum();
                        assert_eq!(components.len(), size + self.fairness_size);
                        certifaiger.justice = (self.justice_sizes.iter())
                            .map(|&n| components.by_ref().take(n).collect())
                            .collect();
                        certifaiger.fairness = components.collect();
                        live.interventions
                            .into_iter()
                            .map(|(s, t)| (witness_lits[&s].var(), witness_lits[&t].var()))
                            .collect()
                    }
                    None => {
                        // Fairness does not restrict finite safety violations, but the checker
                        // still compares each fairness signal: TRUE is a false, hence vacuous,
                        // component predicate.
                        certifaiger.fairness = vec![Lit::TRUE; self.fairness_size];
                        Vec::new()
                    }
                };
                // Also in the symbol table: Caketaiger reads only that, not the comment.
                for &(s, t) in &interventions {
                    let mapped = certifaiger.symbols.get(&s).cloned().unwrap_or_default();
                    let symbol = format!("{mapped} < {}", *t * 2);
                    certifaiger.set_symbol(s, symbol.trim_start());
                }
                Box::new(LivenessWitness {
                    aig: certifaiger,
                    mapping,
                    interventions,
                })
            }
            McBlCertificate::SAT(bl_cex) => {
                let leaf: GHashSet<Var> = self.ts.input().chain(self.ts.latch()).collect();
                // Liveness engines add monitor state; project it away before replaying the
                // trace in the frontend's system.
                let mut bl_cex = bl_cex.filter(|l| leaf.contains(&l.var()));
                // A lasso's property follows the bad properties: it violates that justice
                // property, and no bad property needs to be reached.
                let justice = bl_cex.prop.checked_sub(self.ts.bad.len());
                let mut res = vec!["1".to_string()];
                if let Some(justice) = justice {
                    let mut replay = self.ts.clone();
                    replay.bad.clear();
                    bl_cex.exact_state(&replay, true);
                    res.push(format!("j{justice}"));
                } else {
                    bl_cex.exact_state(&self.ts, true);
                    res.push(format!("b{}", bl_cex.prop));
                }
                // The trace is over the model's own latches and inputs, `x` where a value is
                // left open (those outside the cone of influence).
                let original_line = |values: &LitVec, vars: &[Var]| -> String {
                    let map: GHashMap<Var, bool> = values
                        .iter()
                        .map(|l| (self.original_vars[usize::from(l.var())], l.polarity()))
                        .collect();
                    vars.iter()
                        .map(|v| match map.get(v) {
                            Some(true) => '1',
                            Some(false) => '0',
                            None => 'x',
                        })
                        .collect()
                };
                let latches: Vec<_> = self.model.latchs.iter().map(|l| l.input).collect();
                res.push(original_line(&bl_cex.state[0], &latches));
                for input in &bl_cex.input {
                    res.push(original_line(input, &self.model.inputs));
                }
                res.push(".\n".to_string());
                Box::new(res.join("\n"))
            }
        }
    }

    fn certify(&mut self, model: &Path, cert: &Path) -> bool {
        certifaiger_check(model, cert)
    }
}

pub fn certifaiger_check<M: AsRef<Path>, C: AsRef<Path>>(model: M, certificate: C) -> bool {
    let certificate = certificate.as_ref();
    // A local checker command can run Certifaiger and discharge its generated SAT
    // obligations; the raw certifaiger binary alone is not a verifier.
    if let Some(checker) = std::env::var_os("CERTIFAIGER") {
        return match Command::new(checker)
            .arg(model.as_ref())
            .arg(certificate)
            .output()
        {
            Ok(output) => {
                debug!("{}", String::from_utf8_lossy(&output.stdout));
                if !output.status.success() {
                    error!("{}", String::from_utf8_lossy(&output.stderr));
                }
                output.status.success()
            }
            Err(err) => {
                error!("could not run CERTIFAIGER checker: {err}");
                false
            }
        };
    }
    let output = Command::new("docker")
        .args([
            "run",
            "--rm",
            "--pull=never",
            "-v",
            &format!("{}:{}", model.as_ref().display(), model.as_ref().display()),
            "-v",
            &format!("{}:{}", certificate.display(), certificate.display()),
            "ghcr.io/gipsyh/certifaiger",
        ])
        .arg(model.as_ref())
        .arg(certificate)
        .output()
        .unwrap();
    if output.status.success() {
        true
    } else {
        debug!("{}", String::from_utf8_lossy(&output.stdout));
        debug!("{}", String::from_utf8_lossy(&output.stderr));
        match output.status.code() {
            Some(1) => (),
            _ => error!(
                "certifaiger maybe not avaliable, please `docker pull ghcr.io/gipsyh/certifaiger:latest`"
            ),
        }
        false
    }
}
