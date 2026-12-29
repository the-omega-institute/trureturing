# Selective Stopping by Current Observation

## Abstract

A stopping budget can separate a specified point from designated survivors exactly when it can pay for the full observation class of that point at an allowed separating time.

**Definition 1.1 (Stop signal at an allowed time).**

Lean statement: `D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.Hit`

*Formalization.* `D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.Hit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A signal is true when the clock lies in the closed interval and the rule returns true for the point's current observation. Each time may have its own observation type.

**Definition 1.2 (First stop or survival).**

Lean statement: `D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.firstStop`

*Formalization.* `D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.firstStop` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first true signal stops the point. A point with no true signal receives the horizon plus one.

**Definition 1.3 (Cost of stopping).**

Lean statement: `D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.paid`

*Formalization.* `D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.paid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A point pays the cost at its first stopping time. Survival has zero cost.

**Theorem 1.4 (Exact budget criterion).**

Lean statement: `D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.feasible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a finite carrier, the costs may vary across points. For each point, costs are nonnegative and nonincreasing on the allowed interval. Their values lie in an additive commutative monoid with a preorder preserved by addition.

When the specified point first stops, the rule gives the same stop signal on the whole current observation class. Members already stopped pay at least what they would pay at this time. Those still active stop now. Every designated survivor must have a different observation. Summing the class costs gives the necessary budget.

Conversely, signal stop only at the separating time and only on that observation class. Every member of the class pays exactly the proposed cost at that time. All other points survive, including every designated survivor. Observations may vary arbitrarily across times.

## References

- Truth anchor: `D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.Hit`
- Truth anchor: `D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.feasible_iff`
- Truth anchor: `D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.firstStop`
- Truth anchor: `D5/S3/ConceptDynamics/ExperimentDesign/SelectiveStoppingCost.paid`
