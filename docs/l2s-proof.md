# Liveness-to-safety certificate construction

The L2S engine translates an IC3 invariant for a snapshot reduction into a
Certifaiger liveness witness. The single-component construction follows
[Voiraig's `l2s.cpp`](https://github.com/Froleyks/voiraig/blob/master/src/l2s.cpp).
The generalized construction below uses progress events to preserve
Certifaiger's separate justice and fairness components without requiring a total
order on the IC3 invariant.

This document uses `J_k` for the original AIGER acceptance signals. A violating
infinite execution visits every signal infinitely often. The supported model
has one justice property, with any global fairness signals included among its
components. The frontend preserves their original AIGER shape when serializing
the witness.

## Generalized acceptance as progress events

For multiple acceptance components, add a Boolean monitor `m_k`, initially false,
for every component. Define

```text
seen_k      = m_k OR J_k
complete    = AND_k seen_k
m_k'        = seen_k AND NOT complete
first_k(m)  = NOT m_k AND AND_{j<k} m_j
progress    = OR_k (first_k(m) AND J_k)
M(m)        = NOT AND_k m_k
```

The monitor invariant `M` holds initially and after every transition. Therefore,
exactly one `first_k` is true. A completed round resets every monitor; otherwise,
seen bits only change from false to true.

`progress` occurs infinitely often exactly when all original components occur
infinitely often:

- Every completed round observes every component and contains a progress event.
- Between resets, each progress event advances the first unseen index. There can
  be at most as many such events as there are components before a reset.
- If every component recurs infinitely often, each outstanding round eventually
  completes.

A property needed for the certificate is stronger than this equivalence:

```text
M(s) AND NOT progress(s, input)  =>  first_k(s) = first_k(s') for every k.
```

Indeed, the first unseen component remains unseen, all earlier bits remain set,
and the round cannot complete. Using only `complete` as the reduced acceptance
signal would not give this property.

For a single component, no monitors are necessary: `progress = J_0`,
`first_0 = true`, and `M = true`.

## Totalizing transition constraints

Let the original transition constraint be the conjunction `C(x, input)`. Add an
active latch and remove the constraints from the safety query:

```text
active(0) = true
active'   = active AND C
accept    = active AND C AND progress
```

The original and monitor state still follows its ordinary next-state functions.
After a constraint violation, `active` remains false and no accepting event is
possible. Consequently, accepting infinite executions of this unconstrained
query correspond exactly to accepting executions obeying the original
constraints.

The final witness retains the original constraint `C`, the active latch, and
`active` as part of its invariant. This makes the invariant used below an
unconditional state invariant of the safety query. In particular, its induction
step does not require a constraint on a future input or on the successor state.

Write `z` for all current witness latches: original latches, monitor latches,
and the active latch. Let `T(z, input)` be their combined next-state function.

## Snapshot reduction

Add one snapshot latch `copy_z` for each latch in `z`, a `stored` latch, and a
fresh nondeterministic `store` input:

```text
copy_z(0) = false
stored(0) = false
copy_z'   = if store then z else copy_z
stored'   = stored OR store
bad_l2s   = stored AND accept AND (T(z, input) = copy_z)
```

Snapshot equality includes the monitors and the active latch. Snapshot
replacement remains enabled even after `stored` becomes true. This replacement
is essential for the short inductiveness proof below.

An accepting cycle produces a safety violation by storing its entry state and
closing the cycle immediately after an accepting event. Conversely, a safety
violation closes an accepting cycle in the normalized system. The monitor and
active-latch arguments above transfer that cycle back to the original model.

The existing `Transys::l2s()` reduction has different auxiliary state: it guesses
an initially unconstrained frozen target, remembers encountering it, and
accumulates acceptance observations. Its safety property can be useful for
checking, but its invariant cannot be plugged into the substitutions below.
Those substitutions specifically use the overwriteable snapshot reduction.

## IC3 invariant and substitutions

Let `D(z, copy_z, stored)` be the disjunction of IC3's forbidden state cubes.
Then

```text
I(z, copy_z, stored) = NOT D(z, copy_z, stored)
```

is the safety invariant. With a constraint-free query and ordinary state-based
IC3, it has three properties:

1. It contains every initial state of the reduction.
2. It is preserved for every input and either value of `store`.
3. It excludes `bad_l2s` for every input.

Use the state invariant itself. A complete safety certificate may additionally
contain property and constraint terms. Such terms require a separate argument
before substitution; in particular, input-dependent constraints must not be
silently treated as state predicates. After constraint totalization, the
original safety-property term is redundant on `I`, but extracting the forbidden
state cubes avoids that complication entirely.

Define a binary relation on arbitrary witness states:

```text
R(s, t) = I(z = s, copy_z = t, stored = true).
```

The witness invariant, including its dependence on the current input, is

```text
P(s, input) = active(s) AND M(s) AND R(T(s, input), s).
```

Therefore the witness safety bad literal is

```text
NOT active(s) OR NOT M(s) OR D(z = T(s, input), copy_z = s, stored = true).
```

For each original acceptance component, emit the witness acceptance literal

```text
J'_k(s, t) = D(z = s, copy_z = t, stored = true) OR NOT first_k(s).
```

Certifaiger negates these literals. Its component relations are thus

```text
Q'_k(s, t) = R(s, t) AND first_k(s).
```

Under `M(s)`, their disjunction is exactly `R(s, t)`. For a single justice
property with global fairness, this is also the aggregate relation `Q'` that
Certifaiger reconstructs from the original AIGER shape.

`R` need not be a total order, a transitive relation, or an integer comparison.
Only the obligations below are needed. A lexicographic extension that assumes
a total shoal order, as used for Rlive, is not automatically sound for an
arbitrary L2S invariant.

## Certifaiger obligations

The equations below use `s -> t` to mean the actual witness transition under
the current input. They are the obligations generated by
[Certifaiger](https://github.com/Froleyks/certifaiger/blob/master/src/certifaiger.cpp).

**Reset and Transition simulation.** The witness preserves the original inputs,
latches, initialization, transition functions, and constraints. Its extra
monitors and active latch are witness state, not shared model state. Explicit
mapping identifies the original shared variables. The original safety
property is empty, so the Safety simulation obligation is immediate.

**Base.** Start the reduction in an initial state `(s, copy=0, stored=false)`.
Taking one transition with `store=true` gives
`I(T(s, input), s, true)`. Together with the initial active latch and monitor
invariant, this is `P(s, input)`.

**Inductive.** If `P(s, input_s)` and `s -> t`, then `I(t, s, true)` holds. Apply
invariant preservation from that reduction state using the input at `t` and
`store=true`. It gives `I(T(t, input_t), t, true)`, the relational conjunct of
`P(t, input_t)`. Original constraints preserve `active=true`, and the monitor
update preserves `M`.

**Decrease.** On `s -> t`, `P(s, input_s)` gives `R(t, s)`. Since `M(t)` holds,
this is exactly `Q'(t, s)`, the reverse relation required by Certifaiger.

**Closure.** Suppose `s -> t` and `Q'(s, u)`. The latter gives `I(s, u, true)`.
Apply invariant preservation with `store=false`, keeping the arbitrary snapshot
`u` fixed. This gives `I(t, u, true)`, hence `Q'(t, u)`.

**Liveness.** Suppose `s -> t` and `Q'_k(s, t)`. Then
`I(s, t, true)` and `first_k(s)` hold. Snapshot equality in `bad_l2s` is true
because `T(s, input_s)=t`. Safety of `I`, together with witness `active=true`
and the original constraint, implies `NOT progress(s, input_s)`. Therefore
`NOT J_k(s, input_s)`, as required by the componentwise implication
`Q'_k -> NOT J_k`.

**Consistent.** Suppose `s -> t -> u`, `Q'(s, t)`, and `Q'(t, u)`. The same safety
argument implies no progress event at `s`, so every `first_k` label is unchanged
from `s` to `t`. If `Q'_k(s, t)` holds, its label therefore also holds at `t`.
Combining it with `Q'(t, u)=R(t, u)` proves `Q'_k(t, u)`.

These arguments cover all nine generated outputs: Reset, Transition, Safety,
Liveness, Base, Inductive, Decrease, Closure, and Consistent.

## Encoding details and edge cases

- The rank compares arbitrary state pairs. Give each current state latch a fresh
  input representing its comparison-state value, and record the corresponding
  Certifaiger intervention pair. Include monitor and active latches. Do not
  substitute only the actual next-state function into the rank.
- In contrast, the witness bad literal must use the actual `T(s, input)`.
  Perform each substitution simultaneously; avoid substituting a next-state
  expression a second time while rebuilding the invariant.
- The pure state invariant has no input arguments. Input-dependent acceptance
  and constraints are nevertheless supported because IC3 excludes the reduced
  bad property for every input, and the witness invariant uses actual
  next-state functions under the current input.
- Preserve negated literals, constant resets, and uninitialized original
  latches. The snapshot reset value is arbitrary while `stored=false`; zero is
  a convenient choice.
- The safety search may see arbitrary initial values of the original
  uninitialized latches. Its invariant must cover all of them.
- A dead-end original state, or an input violating `C`, does not require an
  accepting successor. Totalization sends such behavior into an inactive
  region; the witness guards its claims with the original constraints.
- Empty conjunctions and disjunctions need their usual Boolean identities. The
  frontend handles an empty justice property by preserving its external shape
  and, when needed, introducing a synthetic true internal component for
  checking. With no fairness components, the external empty shape has no
  Certifaiger ranking slots, so UNSAT proof output is rejected. Replace the
  empty group by one constant-true component (AIGER literal `1`) and use that
  same normalized model for both checking and verification. SAT traces and
  checking without proof output retain the empty group's original semantics.
- A snapshot counterexample must be projected to the original input and state
  variables before producing the original-model liveness trace. Proof
  restoration must likewise preserve the identities of original shared
  variables through preprocessing.
