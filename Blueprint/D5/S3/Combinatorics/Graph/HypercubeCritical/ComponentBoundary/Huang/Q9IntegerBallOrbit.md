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

**Theorem 1.2 (Four signed order sums recover candidate rank-four coefficients).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallOrbit.endpoint_rows_ternary_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallOrbit.endpoint_rows_ternary_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each chart is a list of adjacent coordinate transpositions acting with exterior signs on the rank-four projection of the join. The two final disjoint transpositions isolate the coefficient on their four-element union in the alternating sum. Each quartet can be moved to that union by a chart. The order differences lie in {−12, 0, 12} exactly when the endpoint join has rank-four coefficients in {−3, 0, 3}. Dividing those coefficients by three gives the candidate rank-four part of the signed eigenword.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallOrbit.centered_weight21_obstruction`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallOrbit.endpoint_rows_ternary_iff`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallObstruction](Q9IntegerBallObstruction.md)
