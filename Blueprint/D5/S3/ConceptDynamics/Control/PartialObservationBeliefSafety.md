# Partial Observation Belief Safety

## Abstract

Partial-observation belief safety is hereditary and finite safe states bound the stabilization horizon.

**Theorem 1.1 (Indefinite viability is hereditary).**

Lean statement: `D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.greatest_downward_closed`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.greatest_downward_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any types of states, actions and observations, deterministic step map and observation function, and safe predicate K: if B is included in C and C belongs to the greatest viable family, then B does too. A belief is a predicate on states. An available action must send its whole image into the safe predicate and preserve viability along every nonempty observation fiber. A smaller belief uses the same action; its image and every fiber are included in the larger corresponding sets. The downward closure of any postfixed family is therefore postfixed.

**Theorem 1.2 (The empty belief is viable exactly when an action exists).**

Lean statement: `D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.greatest_empty_iff_nonempty_action`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.greatest_empty_iff_nonempty_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the empty belief all safety and observation obligations are vacuous, but the existential action requirement is not. Accordingly an empty action type makes even the empty belief nonviable. This handles the degenerate fiber explicitly.

**Theorem 1.3 (Every finite horizon is hereditary).**

Lean statement: `D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.horizon_downward_closed`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.horizon_downward_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural horizon n, if B is included in C and C survives n steps, then B survives n steps. At horizon zero the only condition is inclusion in the safe predicate. The successor horizon inherits the action and applies the induction hypothesis to each nonempty smaller observation fiber, which is included in the larger fiber.

**Theorem 1.4 (A finite list of safe states bounds stabilization by its powerset size).**

Lean statement: `D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.finite_safe_state_horizon_bound`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.finite_safe_state_horizon_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite list of length m that contains every safe state, there exists a natural n no greater than 2^m such that, for every belief B, membership in the greatest viable family is equivalent to n-step safety. The formal bound uses the recursive budget of the covering list: the empty list has budget one, and adding a state doubles the budget. The proof identifies it with two to the power of the list length. A list covering the safe states enumerates all safe beliefs, with repetitions allowed, by taking each state either present or absent. The enumeration has length two to the power of the list length. Every successor horizon is included in its predecessor.

Until stabilization, a surviving safe belief has been lost at each step, so the count of surviving entries in the enumeration decreases strictly. A decreasing natural count cannot drop more often than its initial bound. At stabilization the horizon is postfixed and equals the semantic greatest viable family.

The claim is an exact existence bound for the predicate-level model. It does not assert a runnable policy, a bound on its computational complexity, or a result for belief-dependent available actions.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.finite_safe_state_horizon_bound`
- Truth anchor: `D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.greatest_downward_closed`
- Truth anchor: `D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.greatest_empty_iff_nonempty_action`
- Truth anchor: `D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety.horizon_downward_closed`
