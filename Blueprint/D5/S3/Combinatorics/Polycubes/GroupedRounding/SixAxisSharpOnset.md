# The sharp six-axis starting radius

## Abstract

The least uniform odd starting radius for the common step 120 on six bilateral axes is seven.

**Theorem 1.1 (Exact starting cutoff for step 120).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset.physical_step120_from_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset.physical_step120_from_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix six indexed bilateral axes. Consider a reachable wall-free rectangle with distance at least six and a surjective listing of an exact cover. At each odd radius r, the physical error is the rounded-down relaxed time minus the least attainable tick. The errors at radii r and r + 120 agree for every such rectangle and every odd r at least c exactly when the natural cutoff c is at least six. The smallest such cutoff is six, so the least uniform odd starting radius is seven.

Remove redundant rows and put the threshold weights in nonincreasing order. Their minimal winning masks lie in the finite inventory of upsets for prefix dominance. The proof uses disjoint rows, two complementary pairs whose representatives have different cardinality parities, and binary translation directions. For the remaining covers, an integral translation on the half-radius index preserves the real and grid score brackets on each residue. The translation length divides 60, so the brackets give step 120 in the radius. Each nonempty minimal cover in the inventory occurs in one of these checks.

The threshold with weights (7, 3, 3, 3, 1, 1) and quota 9 has a reachable exact-cover realization. Its errors are one at radius five and zero at radius 125. Thus every smaller natural cutoff admits a failing comparison.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset.physical_step120_from_iff`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffFiveRefutation](SixAxisCutoffFiveRefutation.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix](SixAxisCutoffSix.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod](UniformOddRadiusPeriod.md)
