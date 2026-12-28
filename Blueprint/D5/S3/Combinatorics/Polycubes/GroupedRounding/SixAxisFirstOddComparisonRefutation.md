# A six-axis failure at the first odd comparison

## Abstract

The one-exception physical cutoff on six bilateral axes is at least two.

**Theorem 1.1 (The six-axis cutoff cannot be at most one).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisFirstOddComparisonRefutation.refutes_first_odd_cutoff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisFirstOddComparisonRefutation.refutes_first_odd_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With natural weights (9, 4, 4, 2, 2, 1) and quota 13, the four minimal winning rows can be listed by masks 3, 5, 62 and 25, with axis zero the least significant bit. The column changes are 2, 3, 2, 1, 1 and 2, so the varying exceptional pattern is the column of axis one. Axes three and four share a membership pattern.

At radius one the real box and the parity grid share their only label vector. At radius five the real axis labels (5, 2, 2, 1, 1, 1) give score two in all four rows. Summing the row scores gives twice the first axis label minus twice the last, so the real optimum is two.

All parity-grid row scores are even. Reaching score two would force equality in all four rows, with first and last labels five and one. The row equalities then force the labels of axes one and two to be two, which is incompatible with the odd axis grid. The grid labels (5, 1, 1, 1, 1, 1) give minimum score zero.

The grouped floor gaps at radii one and five are zero and one. The exact finite-window criterion transfers the comparison to the physical cutoff for reachable rectangles and least attainable ticks. Every natural cutoff at most one includes the failed odd starting radius. The least admissible cutoff at six axes remains to be determined.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisFirstOddComparisonRefutation.refutes_first_odd_cutoff`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiveAxisFirstOddComparison](FiveAxisFirstOddComparison.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset](FourAxisOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SmallOddRadiusOnset](SmallOddRadiusOnset.md)
