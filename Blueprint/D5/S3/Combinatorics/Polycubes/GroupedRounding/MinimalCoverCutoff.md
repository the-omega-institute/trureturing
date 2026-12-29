# Minimal covers in the finite cutoff window

## Abstract

The finite odd-radius cutoff window reduces to inclusion-minimal covers, with a constant singleton branch.

**Theorem 1.1 (Antichain covers suffice for the finite window).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/MinimalCoverCutoff.cutoff_window_minimal_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/MinimalCoverCutoff.cutoff_window_minimal_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix an axis count k and a proposed natural cutoff. The right side of the finite-window criterion is unchanged if its cover M is required to be an inclusion antichain. For a given complete bijective listing, retain the inclusion-minimal rows and keep their first-occurrence order.

The minimal rows generate every original row, so both covers have the same upward closure and the same natural-threshold representation. The existing real-score transfer equates their real optima. A reachable rectangle realizing their common threshold family supplies one grid threshold problem. Applying the existing rectangular grid compression and grouped optimum correctness to both covers equates their grid optima, hence the floor gaps.

The retained order inherits the two-change bounds. If two retained rows differ, the image of the old exceptional pattern or a distinguishing retained membership pattern supplies the new varying exception. If every retained row is the same, both optima are attained at the same parity-box endpoint and the floor gap is zero. The singleton case therefore needs no call to the finite-window test, whose varying-exception premise still applies to the remaining covers.

The equivalence is a reduction of the finite verification domain. It does not determine the least six-axis cutoff or prove any comparison inside the remaining antichain family.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/MinimalCoverCutoff.cutoff_window_minimal_rows`
- Dependency: [D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick](../CompactGroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionSubcoverOrder](OneExceptionSubcoverOrder.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/RealGeneratingSubcover](RealGeneratingSubcover.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SmallOddRadiusOnset](SmallOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](../MembershipParityFill.md)
