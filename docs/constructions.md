# Witness constructions

This page describes how `rlive`, `general`, and `l2s` turn a finished proof into a Certifaiger 10.3.1 liveness witness, and why the `l2s` witness is valid. You do not need it to use `ric3`; see [Checking certificates](certificates.md) for that.

All three engines reduce liveness to safety queries, solve those with IC3, and build the witness from the resulting invariants. The witnesses have in common:

- They are circuits over the model's own inputs, latches, and gates. The original constraints and transitions are kept, and preprocessing is undone before the witness is written.
- `MAPPING` entries relate witness variables to model variables. `INTERVENTION` entries introduce fresh inputs that stand for a second, arbitrary state, so that two states can be compared even if a next-state function is constant or shared.
- Both kinds of entries appear in the AIGER comments and, for checkers that read only symbols, in the symbol table (`= model` and `< target`).
- Certifaiger checks nine obligations: `Reset`, `Transition`, `Safety`, `Liveness`, `Base`, `Inductive`, `Decrease`, `Closure`, and `Consistent`.

## `rlive`: ordered regions

`rlive` follows [Voiraig's `rlive.cpp`](https://github.com/Froleyks/voiraig/blob/master/src/rlive.cpp). It repeatedly uses IC3 to find a region of states that cannot reach another accepting state outside the regions found before.

- **Invariant**: Regions are ordered by discovery, and each accepting source lies in a region ranked strictly above its successors. A final IC3 query covers the initial states. The union of all regions is the inductive invariant; its negation is the witness's bad signal.
- **Rank**: The rank of a state is the smallest index of a region containing it. It never increases along a transition and strictly decreases on acceptance.
- **Several justice or fairness signals**: Deterministic monitor latches record which signals have been seen in the current round, and reset when the round completes. The rank compares the region index first and the complement of the monitor mask second. Transitions of equal rank preserve the first unseen signal, which gives `Liveness` and `Consistent` over the original property layout.

The temporary constraints that exclude earlier regions from the search are not part of the witness.

## `general`: acceptance budgets

`general` follows [Voiraig's `multi` branch](https://github.com/Froleyks/voiraig/blob/1172d07978503e300a8d8c23242c486c55dcb163/src/general.cpp). It covers all bad-state and justice properties with one witness that keeps the model's property layout.

1. **Monitors and budgets**: Each justice property gets a one-hot cyclic monitor that waits in turn for each fairness signal and then for each of the property's own signals. Completing a cycle consumes one life from a finite budget, encoded in unary.
2. **Safety query**: IC3 checks the disjunction of all original bad-state signals, invalid monitor phases, and completing a round after the budget is exhausted. A counterexample counts as `SAT` only if it reaches an original bad state or contains a genuine accepting lasso; otherwise the budget is raised. Fairness does not restrict finite safety counterexamples. The trace is written without the monitor latches.
3. **Rank**: If the query is `UNSAT`, the invariant establishes safety and valid phases. The remaining lives and phase bits of all monitors, concatenated, form a lexicographic rank that strictly decreases on progress and stays equal while waiting. With `less(s, t)` and `equal(s, t)` comparing the ranks of arbitrary states, the predicate for each original signal `i` is:

   ```text
   q_i(s, t) = less(s, t) OR (equal(s, t) AND selected_i(s))
   ```

   The emitted AIGER literal is `NOT q_i`. A justice signal is selected by the phase of its own monitor. A fairness signal is selected whenever *any* monitor waits for it, so shared fairness keeps its single original slot. Certifaiger reconstructs the conjunction over the justice properties from these predicates.

If there are several justice properties and no fairness constraints, the properties are also checked separately. When each is proved that way, their proofs are merged into one witness.

## `l2s`: liveness to safety

`l2s` saves a nondeterministically chosen state and uses IC3 to check whether an accepting transition can return to it. The case of a single signal follows [Voiraig's `l2s.cpp`](https://github.com/Froleyks/voiraig/blob/master/src/l2s.cpp). The construction below extends it to several justice and fairness signals through progress events, without requiring a total order on states. The saved state and the input that saves it do not appear in the witness.

### Setting and notation

Consider an AIGER model with one justice property and optional global fairness constraints, whose combined acceptance signals are `J_0, …, J_{m-1}`. A violating infinite execution satisfies the transition constraints at every step and visits every `J_k` infinitely often. The emitted witness preserves the model's original justice and fairness layout.

### 1. Several signals through progress events

For `m > 1` acceptance components, introduce one Boolean monitor latch `m_k` (initialized to `false`) per component:

```text
seen_k     = m_k OR J_k
complete   = AND_k seen_k
m_k'       = seen_k AND NOT complete
first_k(m) = NOT m_k AND AND_{j < k} m_j
progress   = OR_k (first_k(m) AND J_k)
M(m)       = NOT AND_k m_k
```

For `m = 1`, no monitors are needed: `progress = J_0`, `first_0 = true`, and `M = true`.

Key properties:

1. **Monitor invariant**: `M` holds initially and after every step, so in every reachable monitor state exactly one `first_k` holds.
2. **Equivalence**: `progress` holds infinitely often if and only if every `J_k` holds infinitely often (every completed round visits every component and triggers `progress`; between resets, `progress` strictly advances the first unseen index at most `m` times).
3. **Stability without progress**:

   ```text
   M(s) AND NOT progress(s, input)  ==>  first_k(s) = first_k(s')  for all k.
   ```

   Whenever `progress` is false, the first unseen component stays unseen, all earlier bits stay set, and `complete` is false. This property is required for Certifaiger's `Consistent` obligation (using `complete` alone as the reduced acceptance signal would not guarantee it).

### 2. Constraint totalization

Let `C(x, input)` be the conjunction of the original invariant constraints. To make the safety query unconstrained, add a latch `active`:

```text
active(0) = true
active'   = active AND C
accept    = active AND C AND progress
```

Original and monitor latches keep their ordinary transitions. Once `C` fails, `active` stays `false` forever and `accept` can never fire again, so accepting infinite executions of the unconstrained query correspond exactly to constrained accepting executions of the original model.

The final witness retains the original constraint `C`, the `active` latch, and `active` as a conjunct of its invariant. Because the IC3 query itself is constraint-free, its inductive invariant holds unconditionally (without relying on future-step input constraints).

Let `z` denote all witness latches (original latches, monitor latches, and `active`) and `T(z, input)` their combined next-state function.

### 3. Overwriteable snapshot reduction

Augment `z` with a snapshot copy `copy_z`, a Boolean latch `stored`, and a fresh nondeterministic input `store`:

```text
copy_z(0) = false
stored(0) = false
copy_z'   = if store then z else copy_z
stored'   = stored OR store
bad_l2s   = stored AND accept AND (T(z, input) = copy_z)
```

`store` may overwrite `copy_z` even after `stored` is `true`; the one-step inductive proof below depends on this.

An accepting lasso violates `bad_l2s` by asserting `store` on loop entry and closing the loop on an accepting step; conversely, reaching `bad_l2s` exhibits an accepting cycle in the normalized system, which transfers back to the original model.

Upstream rIC3's `Transys::l2s()` instead guesses a frozen target and accumulates observations, so its invariant cannot be used in the substitutions below.

### 4. Extracting the witness from IC3

Let `D(z, copy_z, stored)` be the disjunction of IC3's forbidden state cubes, so `I(z, copy_z, stored) = NOT D(z, copy_z, stored)` is a pure state invariant of the unconstrained reduction:

1. `I` contains all initial states `(z_0, copy_z = 0, stored = false)`.
2. `I` is preserved by every transition for every input and both values of `store`.
3. `I` excludes `bad_l2s` for every input.

Extracting `D` directly (rather than a complete safety certificate that may mention property or constraint terms) guarantees `I` has no input arguments.

Define the binary relation on arbitrary witness states:

```text
R(s, t) = I(z = s, copy_z = t, stored = true).
```

The witness invariant (which depends on the current input through `T`) is:

```text
P(s, input) = active(s) AND M(s) AND R(T(s, input), s),
```

emitted as the witness bad-state literal:

```text
bad_w(s, input) = NOT active(s) OR NOT M(s) OR D(z = T(s, input), copy_z = s, stored = true).
```

For each original acceptance component `k`, emit the witness acceptance literal:

```text
J'_k(s, t) = D(z = s, copy_z = t, stored = true) OR NOT first_k(s).
```

Certifaiger negates `J'_k`, obtaining component relations:

```text
Q'_k(s, t) = R(s, t) AND first_k(s).
```

Under `M(s)`, the disjunction `Q'(s, t) = OR_k Q'_k(s, t)` equals `R(s, t)`. Note that `R` need not be total, transitive, or an integer comparison; only the Certifaiger obligations below are required.

### 5. Proof of the nine Certifaiger obligations

Write `s -> t` for the witness transition `t = T(s, input_s)` under `input_s`.

| Obligation | Proof |
| --- | --- |
| **Reset / Transition** | The witness preserves all original inputs, latches, resets, transitions, and constraints; monitor and `active` latches are witness-only state, and `MAPPING` identifies shared variables. |
| **Safety** | Vacuous (the model has no original bad-state property). |
| **Base** | From initial state `(s, copy = 0, stored = false)` where `I` holds, taking one transition with `store = true` gives `I(T(s, input_s), s, true) = R(T(s, input_s), s)`. Together with initial `active = true` and `M(s)`, this yields `P(s, input_s)`. |
| **Inductive** | If `P(s, input_s)` and `s -> t`, then `I(t, s, true)` holds. Stepping from `(t, s, true)` with `input_t` and `store = true` gives `I(T(t, input_t), t, true)`. Original constraint `C` preserves `active = true` and monitor updates preserve `M`, giving `P(t, input_t)`. |
| **Decrease** | On `s -> t`, `P(s, input_s)` gives `R(t, s)`; with `M(t)`, `Q'(t, s) = R(t, s)`. |
| **Closure** | Given `s -> t` and `Q'(s, u)`, we have `I(s, u, true)`. Stepping with `store = false` keeps `u` fixed and yields `I(t, u, true)`, hence `Q'(t, u)`. |
| **Liveness** | Given `s -> t` and `Q'_k(s, t)`, we have `I(s, t, true)` and `first_k(s)`. Because `T(s, input_s) = t`, `I` excluding `bad_l2s` together with `active(s)` and `C(s, input_s)` implies `NOT progress(s, input_s)`, hence `NOT J_k(s, input_s)`. |
| **Consistent** | Given `s -> t -> u`, `Q'_k(s, t)`, and `Q'(t, u)`, the same `bad_l2s` exclusion gives `NOT progress(s, input_s)`, so `first_k(t) = first_k(s) = true`. Combining with `Q'(t, u) = R(t, u)` gives `Q'_k(t, u)`. |

### 6. Implementation details and edge cases

- **Arbitrary state pairs**: Each witness latch (original, monitor, and `active`) gets a fresh comparison-state input paired with an `INTERVENTION` entry; never substitute only the actual next-state function into `J'_k`.
- **Simultaneous substitution**: In `bad_w`, substitute `T(s, input)` for `z` and `s` for `copy_z` simultaneously so next-state expressions are not re-substituted.
- **Input-dependent acceptance and constraints**: Supported because `I` is a pure state invariant excluding `bad_l2s` for all inputs, while `bad_w` evaluates `T(s, input)` under the current input.
- **Resets and uninitialized latches**: Negated literals, constant resets, reset functions, and uninitialized original latches are preserved; `copy_z` resets to `false` (irrelevant while `stored = false`).
- **Dead-end states**: States with no constraint-satisfying input transition into `active = false`, where no accepting event occurs, while the witness remains guarded by `C`.
- **Empty justice groups**: Handled internally via a synthetic `true` component for solving and `SAT` traces; when no fairness constraints exist, `UNSAT` proof emission is rejected (replace the empty group with constant `1` to certify).
- **Trace projection**: Snapshot counterexamples are projected back onto original inputs and latches, and preprocessing maps are inverted before witness serialization.
