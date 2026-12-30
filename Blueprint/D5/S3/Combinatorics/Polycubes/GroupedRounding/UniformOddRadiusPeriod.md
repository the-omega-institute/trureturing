# Uniform odd-radius periodicity

## Abstract

The number of bilateral axes determines a common period and an explicit starting radius.

**Theorem 1.1 (A common period with an explicit onset).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.explicit_common_odd_onset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.explicit_common_odd_onset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each dimension d up to the axis count k, bound the absolute binary determinant by the square root of (d + 1) to the power d + 1, divided by 2 to the power d and rounded down. Let N be the largest of these bounds and Q the least common multiple of the positive integers up to N. Set C = 8(k + 1)Q² and B = (2(2 + 2k + 2^k)C + 1)^(k + 2^k). For every complete cover listing, the floor gap at radius 2(n + Q) + 1 equals the gap at radius 2n + 1 whenever n is at least QB.

At an optimal vertex, fix the axes that lie at integer box endpoints. Subtract a reference tight row from the other tight rows and divide by two. The fixed axes contribute right-hand sides of the same parity, and column sign changes turn the remaining system into a binary one. The bordered matrix and Hadamard's inequality give the denominator bound. The grid optimum and the floored real optimum then share an affine increment in each residue class. Bounded integer threshold witnesses give an explicit point from which both increments are exact.

**Theorem 1.2 (The same period applies to the least attainable tick).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.explicit_common_physical_onset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.explicit_common_physical_onset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a reachable wall-free rectangle with distance at least its bilateral axis count and a complete listing of an exact cover. At each of the two widths, the least attainable tick exists. The same shift and starting radius apply to the floored relaxed estimate minus that tick.

**Theorem 1.3 (A finite test for a proposed common period).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.physical_common_period_iff_sorted_threshold_window`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.physical_common_period_iff_sorted_threshold_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A shift of 2p is an eventual period for every reachable exact-cover instance in the stated distance range exactly when the comparisons hold on QB ≤ n < QB + Q for the nonempty minimal natural-threshold covers with decreasing weights. One bijective listing per cover suffices. Deleting redundant rows and renumbering the axes preserve the gap.

**Theorem 1.4 (A common radius period on six bilateral axes).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.six_axis_physical_period`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.six_axis_physical_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For six bilateral axes the determinant bound gives N = 14 and Q = 360360. The radius shift is 720720. The least common period and the least onset remain open.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.explicit_common_odd_onset`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.explicit_common_physical_onset`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.physical_common_period_iff_sorted_threshold_window`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.six_axis_physical_period`
- Dependency: [D5/S3/Arith/AbsoluteValues/Heights/Hadamard](../../../Arith/AbsoluteValues/Heights/Hadamard.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod](ArbitraryCoverOddPeriod.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SortedCoverCutoff](SortedCoverCutoff.md)
