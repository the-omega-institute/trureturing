# Sorted weights in the finite cutoff window

## Abstract

Sorted natural weights suffice for the finite odd-radius cutoff test.

**Theorem 1.1 (Finite cutoff criterion with nonincreasing weights).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SortedCoverCutoff.cutoff_window_sorted_weights`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SortedCoverCutoff.cutoff_window_sorted_weights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each natural axis count and cutoff, the physical cutoff holds exactly when the finite criterion holds for an inclusion antichain represented by nonincreasing natural weights and a natural quota. The row count, bijective listing, single varying exception, bounds on ordinary changes and odd-radius window are those of the minimal-cover criterion.

Sort a threshold representation by permuting the axes. Map every row by that permutation and keep its position in the listing. Subset inclusion, row count and the quota inequality are preserved. Each occupied membership pattern maps bijectively to a pattern with the same axis count and the same membership bit at every position.

For each radius, transport real axis labels and grouped grid labels along the corresponding bijections. This preserves the real feasible score set and the optional integer optimum, including when several axes share a pattern. The two radii in each comparison therefore give exactly the original floor gaps.

This restricts the threshold representations that need to be considered. The admissible listings and radius comparisons must still be covered to determine a cutoff value.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SortedCoverCutoff.cutoff_window_sorted_weights`
- Dependency: [D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick](../CompactGroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/MinimalCoverCutoff](MinimalCoverCutoff.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores](RealAxisScores.md)
