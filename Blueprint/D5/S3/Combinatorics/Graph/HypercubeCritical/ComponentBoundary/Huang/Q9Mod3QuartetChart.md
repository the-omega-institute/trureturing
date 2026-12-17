# Solving the signed quartet boundary equations

## Abstract

The mod-three quartet chart of the nine-cube

**Theorem 1.1 (A cycle on pairs fixes the affine origin).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9Mod3QuartetChart.quartet_chart_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9Mod3QuartetChart.quartet_chart_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the increasing-axis exterior signs on masks and reduce coefficients modulo three. The pair word P has D P = 0. The quartet word L satisfies D L = -U P and U L = 0 exactly when it is the sum of U(e1 wedge P) and the homogeneous word U D(e1 wedge m) reconstructed from its quartet coefficients containing axis 0 and omitting axis 1.

The free coordinates are triples on the other seven axes. The chart solves the mod-three boundary stage of the single-seam reduction for Hong, Wu and Xia Problem 2. Forbidden quartet coordinates become linear equations on the free cubic word. The integer ternary, seam, and support conditions are additional constraints. See Requests #1924, comment 7631448637.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9Mod3QuartetChart.quartet_chart_iff`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallObstruction](Q9IntegerBallObstruction.md)
