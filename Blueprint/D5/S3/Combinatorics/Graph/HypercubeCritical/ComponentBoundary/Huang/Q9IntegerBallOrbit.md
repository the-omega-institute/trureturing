# Signed transport along the coordinate permutations

## Abstract

The integer ball obstruction at every quartet of the nine-cube

**Theorem 1.1 (Every rank-four center has the same obstruction).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallOrbit.centered_weight21_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallOrbit.centered_weight21_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The word at a quartet is obtained by applying the signed lower boundary and then the signed upper boundary to the indicator of the quartet, and subtracting three copies of that indicator.

Swapping adjacent coordinates changes the sign of a basis word exactly when both coordinates are occupied. The resulting signed permutation commutes with both boundaries and preserves vacant facets. Moving each occupied coordinate left across vacant coordinates takes any quartet to the first four axes and preserves the phase at its center.

Two ternary integer fillings with equal signed lower boundary and a vacant facet at each quintet therefore cannot differ modulo three by the centered word with either common sign. Swapping the two fillings negates the difference while retaining all hypotheses.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallOrbit.centered_weight21_obstruction`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallObstruction](Q9IntegerBallObstruction.md)
