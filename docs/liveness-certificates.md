# Liveness certificates

Build rIC3 with `cargo build --release`, then run:

```sh
target/release/ric3 check model.aig --ui false --cert witness.aag rlive
target/release/ric3 check model.aig --ui false --cert witness.aag l2s
target/release/ric3 check model.aig --ui false --cert witness.aag portfolio
```

`rlive` uses ordered regions; `l2s` uses a saved-state liveness-to-safety
reduction checked by IC3. `liveness-to-safety` is an alias for `l2s`. For a
justice model, `portfolio` selects `live_default`, running `rlive`, `l2s`, and
`general` and returning the first completed result with its certificate. Use
`portfolio --config live_rlive`, `live_l2s`, or `live_general` to run one
worker through the portfolio's preprocessing and certificate path. Safety
models keep the safety portfolio. The `general` engine uses IC3 acceptance
budgets for multiple signals; see [multiple signals](multiple-signals.md).

`UNSAT` means no fair accepting infinite execution
exists. Its certificate is an ASCII AIGER witness circuit. `SAT` produces an
AIGER counterexample trace; `UNKNOWN` does not produce a certificate. The `.aig`
and `.aag` model formats are both accepted.

## Checking a proof

Use a liveness-capable version of [Certifaiger](https://github.com/Froleyks/certifaiger).
Validation during development used commit
`29d6d3fe4cbac4b9fb6535326c8caf01ff2bd1a4` (10.3.1). The repository's standard
build supplies `certifaiger`, `aigsplit`, `aigtocnf`, `kissat`, and `aigsim`.

```sh
python3 scripts/check-liveness-certificate.py model.aig witness.aag \
  --bin-dir /path/to/certifaiger/bin
```

The script checks all nine obligations: Reset, Transition, Safety, Liveness,
Base, Inductive, Decrease, Closure, and Consistent. Every SAT solver invocation
must return UNSAT. It rejects missing obligations and tool failures. Running the
bare `certifaiger` executable only generates the obligations; its successful
exit alone does not validate a proof. A counterexample trace (a file that does
not start with an AIGER header) is checked with `aigsim -c` instead.

To use the same checker through rIC3's `--certify` option:

```sh
export CERTIFAIGER="$PWD/scripts/check-liveness-certificate.py"
export CERTIFAIGER_BIN=/path/to/certifaiger/bin
target/release/ric3 check model.aig --cert witness.aag --certify rlive
```

`CERTIFAIGER` names an executable wrapper accepting a model and a certificate
and returning success only after validation. Without this setting, the Docker
checker integration remains the default. Ensure that checker supports the
liveness format. The supplied Python script checks proof circuits; use the
AIGER trace simulator for SAT counterexamples.

## Supported models

The AIGER frontend supports one justice property with any number of components,
plus global fairness constraints. Acceptance signals may depend on inputs.
Constraints, nondeterministic latch initialization, and reset functions (latches
reset to any literal) are preserved. An empty justice set has the usual vacuous
acceptance semantics. Original output signals are ignored when an explicit
justice property is present.

An empty justice group with no fairness signals has no ranking slots in the
current Certifaiger format. Plain checking and SAT counterexample output remain
supported, but rIC3 rejects requested UNSAT proof output for this shape before
writing the certificate. To obtain a proof, replace the empty group with a
single constant-true component: for ASCII AIGER, change its justice-group size
from `0` to `1` and add literal `1` in the justice-literal section. This
preserves acceptance semantics and provides a ranking slot. Pass this same
normalized model to both rIC3 and Certifaiger.

Certifaiger requires consecutively numbered inputs followed by latches in the
model. For sparse ASCII AIGER models, first use AIGER's `aigtoaig` to produce a
canonical binary model, and pass that same model to both rIC3 and the checker.

Multiple justice properties and mixed safety/justice models require the
`general` engine; the other engines reject them. Use `rlive`, `l2s`, `general`,
or `portfolio` for liveness; the safety engines and safety portfolio
configurations reject justice properties, and lemma sharing between liveness
workers is unsupported. Bounds apply to the internal IC3 queries; an
inconclusive query returns UNKNOWN without a proof. Portfolio bounds propagate
to its liveness workers, while its time limit controls the whole run, including
certificate construction.

## Construction

### Rlive

The implementation follows the ordered-region construction in
[Voiraig's rlive proof logger](https://github.com/Froleyks/voiraig/blob/master/src/rlive.cpp).
An IC3 query discharges a region that cannot reach another accepting state
outside previously discharged regions. Each such region is retained in
discovery order. Its accepting source is recorded as a separate region ranked
above its successors. The last IC3 query supplies coverage from the original
initial states. Their union is the inductive invariant; its negation is emitted
as an AIGER bad signal.

The least index of a containing region is a finite rank. It never increases
along a transition, and decreases strictly at acceptance. The witness's justice
signal encodes strict decrease between arbitrary states. Fresh input
placeholders represent the second state. `INTERVENTION` comments tell
Certifaiger how to substitute those placeholders, including when the real
next-state functions are constant or shared. The witness starts with the
model's own inputs, latches, and gates as read, and `MAPPING` comments map
every model input and latch to its copy. The symbol table repeats both
(`= model` and `< target`), for checkers that read only the symbols.

For generalized justice/fairness, deterministic monitor bits record which
components have occurred in the current round. Completing a round clears the
bits and generates normalized acceptance. The rank compares the region index
first and the complement of the monitor bit mask second. For each original
component, its negated witness signal is true only when there is no strict
rank decrease and that component is the first unseen one. Equal-rank steps
preserve this choice and require that component to be false. This provides the
component-wise liveness and consistency obligations without changing the
original justice/fairness layout.

Search constraints used to exclude discharged regions are never emitted as
assumptions in the witness. The original constraints and transition functions
are retained. Preprocessing maps are inverted before serializing the proof.

### Liveness to safety

The `l2s` engine saves a nondeterministically selected state and asks IC3
whether an accepting transition can return to that saved state. Its certificate
is derived directly from the resulting safety invariant, following
[Voiraig's L2S proof logger](https://github.com/Froleyks/voiraig/blob/master/src/l2s.cpp).
Substituting the actual successor and current state yields the witness invariant;
substituting arbitrary current and comparison states yields the ranking relation.
The saved-state latches and save input are eliminated from the certificate.

For generalized justice/fairness, deterministic seen bits track each round.
Normalized acceptance records progress on the first unseen component. A step
without progress preserves that component, providing Certifaiger's Consistent
obligation. Input constraints are totalized in the safety query with an active
monitor; the certificate retains the original constraints. The derivation and
proof obligations are detailed in [L2S proof construction](l2s-proof.md).

## Regression tests

```sh
export CERTIFAIGER="$PWD/scripts/check-liveness-certificate.py"
export CERTIFAIGER_BIN=/path/to/certifaiger/bin
cargo test --locked
```

The liveness suite checks both engines and the liveness portfolio in both
preprocessing modes, including generalized justice, fairness, constraints,
input-dependent acceptance, initial-state nondeterminism, and variable mappings
after simplification. Mutation tests require the checker to reject damaged
ranking predicates and invariants. Without `CERTIFAIGER`, the tests check results and AIGER structure,
but skip external certificate acceptance and mutation checks.

For a reproducible independent state-space check of small random models:

```sh
CERTIFAIGER_BIN=/path/to/certifaiger/bin python3 tests/fuzz_liveness.py --cases 100
CERTIFAIGER_BIN=/path/to/certifaiger/bin \
  python3 tests/fuzz_liveness.py --engine l2s --cases 100
CERTIFAIGER_BIN=/path/to/certifaiger/bin \
  python3 tests/fuzz_liveness.py --engine portfolio --portfolio-config live_l2s --cases 100
```

This compares both preprocessing modes against an explicit reachable-SCC
oracle, validates every UNSAT certificate, and simulates SAT witnesses with
`aigsim` (required by the random-model runner). Generated models, witnesses,
and checker logs remain under `target/liveness-fuzz`.
