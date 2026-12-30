# The least cutoff on an odd number of axes

## Abstract

The physical four-radius comparison has a sharp uniform cutoff for odd axis counts.

**Theorem 1.1 (Twice the axis count minus eight is the least cutoff).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SharpOddPhysicalCutoff.sharp_odd_least_cutoff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SharpOddPhysicalCutoff.sharp_odd_least_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let k count the bilateral axes and be odd and at least seven. For a reachable wall-free rectangle at distance at least k, take a complete listing of an exact cover. One occupied membership pattern must vary. Every other occupied pattern may change at most twice. Compare the floored timing errors at each odd r at or above the cutoff c and at r + 4, using the least attainable ticks at widths r + 1 and r + 5 whenever both exist. The least natural cutoff valid for all such comparisons is twice k minus eight. At nine axes it is ten.

Reduce to inclusion-minimal rows and group the row pairs by membership in the exceptional pattern. Each of the real bounds and each of the two grid layers uses four affine terms with common slopes determined by ordinary-axis overlaps. At the first possible odd radius, twice k minus seven, a reversal can move an even real bound by at most one unit in the doubled numerator without changing the integer quotient.

For a grid layer, a reversal that would change that quotient forces two same-class pairs to attain their largest possible deficits. A mixed pair from their supports contradicts the required mixed minimum. Thus in each divided envelope the minimum can be attained by a term of the same least slope. Increasing r by four adds this slope to each divided envelope and preserves their difference.

The preceding even dimension supplies the lower bound through axis descent. The upper-bound argument also covers five axes starting at odd radius five. It leaves the earlier five-axis comparisons to their own proofs. These statements concern the floored physical timing discrepancy.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SharpOddPhysicalCutoff.sharp_odd_least_cutoff`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/AxisCountCutoff](AxisCountCutoff.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/EvenAxisCutoffLowerBound](EvenAxisCutoffLowerBound.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/MinimalCoverCutoff](MinimalCoverCutoff.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SharpEvenPhysicalCutoff](SharpEvenPhysicalCutoff.md)
