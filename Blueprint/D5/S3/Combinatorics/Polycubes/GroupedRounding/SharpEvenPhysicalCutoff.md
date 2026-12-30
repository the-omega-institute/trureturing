# The least cutoff on an even number of axes

## Abstract

The physical four-radius comparison has a sharp uniform cutoff for even axis counts.

**Theorem 1.1 (Twice the axis count minus six is the least cutoff).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SharpEvenPhysicalCutoff.sharp_even_least_cutoff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SharpEvenPhysicalCutoff.sharp_even_least_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let k be even and at least six. For a reachable wall-free rectangle at distance at least k, consider an exact cover with a complete row listing. One occupied membership pattern must vary and each other pattern may change at most twice. For each eligible odd radius, compare the floored timing errors at that radius and four larger when both least attainable ticks exist. The least natural cutoff that works uniformly is twice k minus six. In particular, the eight-axis cutoff is ten.

Reduce the cover to its inclusion-minimal rows. Separate the rows by membership in the exceptional block. In each pair class, first minimize the ordinary overlap and then maximize the deficit, which counts ordinary absences and the grid residue losses. The same three overlap counts determine the candidate slopes in the real and both grid optimizations.

When both classes have at least two rows, a minimizing same-class pair consists of distinct rows. Incomparability leaves at least two differences in such a pair and at least one in a mixed pair. This sharpens the intercept bounds. The only two potential reversals with a one-unit slope gap would force saturated deficits. The corresponding supports force an incompatible mixed or same-class minimum. If a class has only one row, the mixed bound dominates both that class's diagonal bound and the combined bound.

At the first eligible odd radius, twice k minus five, one can choose a minimizing bound with the same slope in all three optimizations. Shifting the radius by four gives the same score increment for the real optimum and the rounded grid optimum. The even-axis lower-bound family makes any smaller cutoff fail. This sharpness statement concerns the physical floor gap with one exceptional mode and even axis count.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SharpEvenPhysicalCutoff.sharp_even_least_cutoff`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/EvenAxisCutoffLowerBound](EvenAxisCutoffLowerBound.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/MinimalCoverCutoff](MinimalCoverCutoff.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/PhysicalCutoffByAxisParity](PhysicalCutoffByAxisParity.md)
