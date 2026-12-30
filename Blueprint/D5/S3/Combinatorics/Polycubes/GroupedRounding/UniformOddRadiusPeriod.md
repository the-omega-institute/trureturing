# Uniform odd-radius periodicity

## Abstract

The number of bilateral axes determines a common period and an explicit starting radius.

**Theorem 1.1 (A common period with an explicit onset).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.explicit_common_odd_onset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.explicit_common_odd_onset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each dimension d from zero up to the axis count k, bound the absolute determinant of a binary matrix by floor(sqrt((d + 1)^(d + 1)) / 2^d). Let N be the largest of these bounds and Q the least common multiple of the positive integers up to N. Set C = 8(k + 1)Q² and B = (2(2 + 2k + 2^k)C + 1)^(k + 2^k). Fix any finite family of subsets of the k axes and any surjective listing indexed by m + 1 rows. The floor gap is the floor of half the real optimum minus half the grid optimum. Its values at radii 2(n + Q) + 1 and 2n + 1 are equal for every natural n at least QB.

Choose an optimal vertex using the finite score polytope. The kernel of its tight row normals is zero. Fix the axes at integer box endpoints. Subtract a reference tight row from the other tight rows and divide by two. The fixed axes contribute right-hand sides of the same parity, and column sign changes turn the remaining system into a binary one. The bordered matrix and Hadamard's inequality give the denominator bound. The grid optimum and the floored real optimum then share an affine increment in each residue class. The fixed-cover score shift supplies the common increment, and bounded integer threshold witnesses give an explicit point from which both optima attain it.

**Theorem 1.2 (The gap at the least attainable tick has the same period).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.explicit_common_physical_onset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.explicit_common_physical_onset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a reachable wall-free rectangle of distance D with an indexing of its bilateral axes by Fin k, k ≤ D, and a surjective listing of an exact cover. For each n ≥ QB, the least attainable ticks exist at widths 2n + 2 and 2(n + Q) + 2. The physical gap at radius 2n + 1 evaluated at the first tick equals the physical gap at radius 2(n + Q) + 1 evaluated at the second tick. The physical gap at each width is the floored relaxed time minus its least tick. The optimal fill-rate theorem supplies the ticks and the exact timing identity reduces both gaps to the grouped floor gap.

**Theorem 1.3 (A finite test for a proposed common period).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.physical_common_period_iff_sorted_threshold_window`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.physical_common_period_iff_sorted_threshold_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all natural k and p, the following two conditions are equivalent. First, there is a natural K such that for every reachable rectangle with k indexed bilateral axes, distance at least k, an exact cover and surjective listing, the physical gaps at least ticks for radii 2n + 1 and 2(n + p) + 1 agree for every n ≥ K. Second, take any nonempty inclusion antichain M of axis subsets and any nonincreasing natural weights and natural quota such that an axis subset contains a row of M exactly when its total weight reaches the quota. There is a bijective listing of M for which the grouped floor gaps at 2n + 1 and 2(n + p) + 1 agree for every natural n with QB ≤ n < QB + Q.

The natural-threshold realization theorem supplies a reachable rectangle with sufficient distance for each tested cover. In the other direction, deleting redundant rows and renumbering the axes preserve the real and grid scores used in the gap.

**Theorem 1.4 (A common radius period on six bilateral axes).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.six_axis_physical_period`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.six_axis_physical_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For six bilateral axes the determinant bound gives N = 14 and Q = 360360. With reachability, distance at least six and a surjective exact-cover listing, the gaps evaluated at the respective least ticks at radii 2n + 1 and 2n + 1 + 720720 agree for n ≥ QB, using Q and B at six axes. The least positive common period and the least onset remain open.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.explicit_common_odd_onset`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.explicit_common_physical_onset`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.physical_common_period_iff_sorted_threshold_window`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod.six_axis_physical_period`
- Dependency: [D5/S3/Arith/AbsoluteValues/Heights/Hadamard](../../../Arith/AbsoluteValues/Heights/Hadamard.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ConvexFillRate](../ConvexFillRate.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FillTimePeriodicity](../FillTimePeriodicity.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](../GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod](ArbitraryCoverOddPeriod.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset](FourAxisOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/MinimalCoverCutoff](MinimalCoverCutoff.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionCutoffLowerBound](OddRadiusOneExceptionCutoffLowerBound.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual](OddRadiusOneExceptionEventual.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores](RealAxisScores.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SmallOddRadiusOnset](SmallOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SortedCoverCutoff](SortedCoverCutoff.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](../IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Observer/Separation/FixedSkeletonWeightedInclusion/RowCertificates](../../../Observer/Separation/FixedSkeletonWeightedInclusion/RowCertificates.md)
