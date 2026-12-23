# Finite affine constraints in a coordinate box

## Abstract

Finite row selections admit a common correction exactly when their row weights satisfy a box bound.

**Theorem 1.1 (A row-stochastic certificate for box feasibility).**

Lean statement: `D5/S3/Analytic/Convexity/FiniteBoxFeasibility.box_row_choice_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Convexity/FiniteBoxFeasibility.box_row_choice_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each row chooses one column. The cost of a selection is affine in the common correction, whose coordinates are bounded in absolute value. There is a correction satisfying all selections exactly when every row-stochastic weight matrix has a nonnegative box support bound.

Shifting the box to nonnegative coordinates exposes the Farkas multipliers for the upper faces. Normalized weights on deterministic selections push forward to their row marginals. Conversely, a common correction bounds every weighted row cost through the support function of the box.

## References

- Truth anchor: `D5/S3/Analytic/Convexity/FiniteBoxFeasibility.box_row_choice_iff`
- Dependency: [D5/S3/Analytic/Convexity/FarkasAlternative](FarkasAlternative.md)
