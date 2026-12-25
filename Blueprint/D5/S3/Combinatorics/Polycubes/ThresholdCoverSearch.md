# Finding a Four-Row Inclusion Cover

## Abstract

A search for at most five minimal feasible sets determines whether a rectangle admits a four-row inclusion cover.

**Theorem 1.1 (The threshold search supplies a cover or excludes every four-row cover).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.rectangle_cover_search`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.rectangle_cover_search` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Number the bilateral axes in decreasing order of their nonnegative margin gaps. For an aligned sign vector, the weighted score is twice the sum of the gaps on the positive axes minus the sum of all gaps. A positive set is feasible exactly when its gap sum reaches the corresponding integer quota.

The search branches on selecting or omitting each axis. It prunes a prefix when its sum plus the weight of every remaining axis is below the quota. At the first crossing, the last selected axis has a least gap among those selected. Removing any selected axis therefore makes the sum fall below the quota. For a positive quota every minimal feasible set has a unique first-crossing path. A zero quota returns the empty set immediately.

If the search exhausts its branches before collecting five sets, the returned sets cover the feasible family by inclusion. Every feasible inclusion cover contains each minimal feasible set, so five distinct outputs certify that every cover has at least five rows. With k bilateral axes and r returned sets the search visits at most 1 + 2kr nodes, including rejected children. This count begins after sorting and excludes the bit cost of arithmetic and the cost of evaluating a least fill tick.

**Theorem 1.2 (Five equal gaps give five minimal feasible sets).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.equal_gap_five_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.equal_gap_five_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All five left margins are one, all five right margins are two, and the coarse distance is six. The quota is one. The five minimal feasible sets are the five singletons, so the search returns five rows.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.equal_gap_five_rows`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.rectangle_cover_search`
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](MembershipParityFill.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/OrderedFillProbe](OrderedFillProbe.md)
