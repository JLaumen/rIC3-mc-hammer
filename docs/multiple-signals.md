# Multiple safety and liveness signals

Select `general` to check an AIGER model containing multiple bad signals,
multiple justice groups, generalized justice components, and shared global
fairness. `multi-signal` is an alias.

```sh
cargo build --release --locked
target/release/ric3 check model.aig --ui false --cert witness.aag general
python3 scripts/check-liveness-certificate.py model.aig witness.aag \
  --bin-dir /path/to/certifaiger/bin
```

This is an opt-in IC3 acceptance-budget engine. The existing `rlive`, `l2s`,
and portfolio paths still handle their existing single-justice-group inputs.
`general` takes the original AIGER property layout directly; as a worker of the
liveness portfolio it checks a single justice group. It checks every property;
`--prop` is rejected.

## Results and limits

`SAT` means either an original bad signal is reachable under the constraints,
or there is an infinite constrained execution on which every fairness signal
and every component of at least one justice group occurs infinitely often.
Fairness does not restrict finite safety counterexamples. The trace identifies
the original violated property as `bN` or `jN` and projects away monitor state.

`UNSAT` means all safety and liveness properties hold. The proof is one ASCII
AIGER witness circuit with the original justice group sizes and fairness
positions, an inductive safety invariant, and explicit `MAPPING` and
`INTERVENTION` comments, repeated in the symbol table. Run the checker against
the original model. No separate certificate files or normalized model are
required.

Budgets start at zero, then grow through 1, 2, 4, and so on. `--max-budget N`
caps growth (including a final query at N when it is not a power of two).
`--workers N` checks N budgets at once, each in its own IC3 thread (default: 4,
at most one per core, cores taken as half the available threads); a worker
whose budget ends spurious takes the next budget not started, and the first
decision stops the others. With several justice groups and no fairness, one
worker checks the budgets of all groups together while `--group-workers N`
(default: one per core, less one) check each group alone, smallest budget
first; a group's proof stops its other budgets. The answer is the first proof
of all groups together, the per-group proofs merged into one certificate once
every group is proved, or the first real counterexample. `--time-limit`
applies across budget queries and proof construction, and `--start`, `--end`,
and `--step` configure the internal IC3 queries. An inconclusive query ends its
worker. When no worker decides, or the limit is exhausted, the result is
`UNKNOWN` and no certificate is written. As with other engines, a certificate
path left by a previous invocation is not evidence for a new UNKNOWN result.
Large acceptance bounds can require substantial memory because the budget
encoding is unary.

Empty justice groups with fairness are supported. An empty justice group
without fairness accepts every infinite legal execution, but has no ranking
slots in Certifaiger's original-model format. Plain checking and SAT traces
are supported; requested UNSAT proof output is rejected before writing. To
certify such a model, replace each empty group by one constant-true component
(AIGER literal `1`) and pass that same normalized model to both tools.
Latch resets may be any literal (reset functions, as in Certifaiger's AIGER
extension).
For sparse ASCII models, first canonicalize with AIGER's `aigtoaig`, since
Certifaiger requires consecutive input/latch numbering.

## Construction

The implementation follows the acceptance-budget backend in
[Voiraig's multi branch](https://github.com/Froleyks/voiraig/blob/1172d07978503e300a8d8c23242c486c55dcb163/src/general.cpp).
Each justice group has its own cyclic monitor over the global fairness signals
followed by that group's components. A one-hot phase waits for one signal at a
time. Completing a round consumes one unit of a finite unary budget. IC3 checks
the disjunction of all original bad signals, invalid phase states, and a round
completed after the budget is exhausted. A budget counterexample is reported
as SAT only after finding an original safety violation or an actual accepting
loop; otherwise its worker moves on to the next budget.

For an UNSAT query, the restored IC3 safety proof supplies the invariant. Rank
bits concatenate every monitor's remaining lives and phases, in that order.
They decrease lexicographically on progress and remain equal while a monitor
waits. Write `less(s,t)` and `equal(s,t)` for comparison of arbitrary states.
For each original signal the checker predicate is

```text
q_i(s,t) = less(s,t) OR (equal(s,t) AND selected_i(s)).
```

The AIGER acceptance literal is `NOT q_i`. Each justice component is selected
by its own monitor phase; a fairness component is selected when any monitor
waits for it. Thus shared fairness occupies exactly one original slot even
when several groups use it. Explicit fresh target inputs and intervention
mappings make the comparison independent of aliased or constant next-state
functions.

This common rank is essential: simply copying one normalized acceptance
predicate into every original signal would not establish component-wise
liveness and consistency. Certifaiger reconstructs the conjunction across
justice groups, each containing the disjunction of its component predicates
and shared fairness predicates. The invariant proves phase validity rather
than assuming it. All nine checker obligations are discharged: Reset,
Transition, Safety, Liveness, Base, Inductive, Decrease, Closure, and Consistent.

## Reproducible validation

```sh
export CERTIFAIGER="$PWD/scripts/check-liveness-certificate.py"
export CERTIFAIGER_BIN=/path/to/certifaiger/bin
cargo test --locked
python3 tests/fuzz_liveness.py --engine general --cases 100 --start-seed 0
```

The random runner uses an independent reachable-state/SCC oracle, exercises
both preprocessing modes, checks every UNSAT proof through Certifaiger and
Kissat, and simulates every SAT trace with upstream `aigsim`. It verifies that
the trace names an oracle-violated original property. Models, oracle results,
commands, proof/trace files, and checker logs remain in the chosen output
directory (default `target/liveness-fuzz`). The regression tests also require
rejection of damaged component predicates and invariants when `CERTIFAIGER`
is set.

Validation on 2026-10-16 used Certifaiger
`29d6d3fe4cbac4b9fb6535326c8caf01ff2bd1a4`. All 59 Rust tests passed with the
external checker enabled. The explicit-state campaign covered 300 seeds
(`260013` through `260312`) in both preprocessing modes: 206 accepted proof
circuits and 394 validated SAT traces. An additional 100 models from upstream
`aigfuzz` (`301000` through `301099`, alternating `-a -2 -s` and
`-a -2 -s -L`) passed in both modes: 62 accepted proofs and 138 valid traces,
with no UNKNOWN results or timeouts. Release-build proof and trace smoke
checks also passed.
