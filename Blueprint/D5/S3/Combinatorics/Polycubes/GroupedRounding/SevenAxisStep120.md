# Step 120 fails on seven axes

## Abstract

A single threshold cover rules out 120 as a common eventual radius step on seven axes.

**Theorem 1.1 (A persistent error difference at step 120).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisStep120.refutes_step120`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisStep120.refutes_step120` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the threshold cover with weights (7, 2, 2, 2, 2, 1, 1) and quota 9. For odd radius r at least seven, the real score optimum is r/7. At equality the heavy label is r, the four labels with weight two are 2r/7, and the two labels with weight one are r/7.

At r = 14h + 7, the four labels with weight two would have to be even to attain the real optimum. Every admissible grid label is odd and each row score is odd, so the grid optimum is at least two below the real optimum. At r = 14h + 1, with h positive, the grid attains 2h − 1 and the floor gap is zero.

Adding 120 to 14h + 7 gives 14(h + 9) + 1. This difference persists for arbitrarily large h. The sorted threshold window transfers the discrepancy to reachable wall-free rectangles with seven indexed bilateral axes, distance at least seven and complete listings of exact covers. The physical errors use the least attainable ticks at widths r + 1 and r + 121.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisStep120.refutes_step120`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores](RealAxisScores.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod](UniformOddRadiusPeriod.md)
