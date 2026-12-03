# Nested slice bounds for the residual profiles

## Abstract

Nested slice bounds for the residual profiles

**Theorem 1.1 (Reduction of both maxima to the axial exclusions).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/NestedSlices.exact22_23_of_axial`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/NestedSlices.exact22_23_of_axial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n ≥ 4 and t < 3^n, AxialExclusion implies that the proposed values are the greatest attainable scores at 22 and 23 shifts with occupancy t. For cube slices X, Y, Z, put M = |X| + |Y| + |Z|. AxialExclusion applies when (|X|, |Y|, |Z|, q) is one of (0,5,5,6), (1,3,6,6), (0,4,6,6), (1,2,7,6), (0,5,6,6), (0,6,6,6), (2,2,8,6), (1,3,8,7), (2,2,9,7), (2,3,9,7). It excludes simultaneous horizontal scores at least M − q along each of the three cube axes and a cross score equal to M − q in the sense that crossScore(X,Y,Z) + q = M. The horizontal score sums the three within-slice overlaps at the given shift, and the cross score sums the three pairwise intersections. In the other large-residue branch, saturation gives nested slices and the support argument supplies at least six overlaps in total on directions omitted by the 11-shift prefix.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/NestedSlices.exact22_23_of_axial`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberReduction](FiberReduction.md)
