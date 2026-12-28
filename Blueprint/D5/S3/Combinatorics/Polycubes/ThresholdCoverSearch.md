# Finding a Four-Row Inclusion Cover

## Abstract

A search for at most five minimal feasible sets determines whether a rectangle admits an inclusion cover with at most four rows.

**Theorem 1.1 (A signed threshold is a quota on the positive set).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.positive_set_quota`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.positive_set_quota` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural weights, add the total weight to the integer signed threshold, divide by two, round up, and truncate at zero. The resulting natural quota is met exactly by the positive sets of feasible sign vectors.

**Theorem 1.2 (The threshold search decides whether at most four rows cover the family).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.rectangle_cover_search`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.rectangle_cover_search` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jochen Staudacher; László Á. Kóczy; Izabella Stach; Jan Filipp; Marcus Kramer; Till Noffke; Linus Olsson; Jonas Pichler; Tobias Singer (2021). *Computing power indices for weighted voting games via dynamic programming*. DOI: [10.37190/ord210206](https://doi.org/10.37190/ord210206). URL: <https://real.mtak.hu/138847/1/157620-20published.pdf>.

*Commentary.*

Number the bilateral axes in decreasing order of their nonnegative margin gaps. For an aligned sign vector, the weighted score is twice the sum of the gaps on the positive axes minus the sum of all gaps. A positive set is feasible exactly when its gap sum reaches the integer quota. Add the sum of all gaps to the signed threshold, divide by two, round up, and take the maximum with zero.

The search branches on selecting or omitting each axis. It prunes a prefix when its sum plus the weight of every remaining axis is below the quota. At the first crossing, the last selected axis has a least gap among those selected. Removing any selected axis therefore makes the sum fall below the quota. For a positive quota every minimal feasible set has a unique first-crossing path. A zero quota returns a single row, the empty set. If the quota exceeds the sum of all gaps, the feasible family and the returned cover are both empty. Each boundary case visits one node. The cited work uses the last-item test with positive integer weights in a recurrence that counts minimal coalitions.

If the search exhausts its branches before collecting five sets, the returned sets cover the feasible family by inclusion. Every feasible inclusion cover contains each minimal feasible set, so five distinct outputs certify that every cover has at least five rows. With k bilateral axes and r returned sets the search visits at most 1 + 2kr nodes, including rejected children. This count begins after sorting and excludes the bit cost of arithmetic and the cost of evaluating a least fill tick.

**Theorem 1.3 (Five unit gaps at quota one give five minimal feasible sets).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.equal_gap_five_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.equal_gap_five_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All five left margins are one, all five right margins are two, and the coarse distance is six. The quota is one. The five minimal feasible sets are the five singletons, so the search returns five rows. In the general checker theorem for these margins and distance, cardinality five eliminates the at-most-four branch. The remaining branch gives a lower bound of five on every feasible inclusion cover.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.equal_gap_five_rows`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.positive_set_quota`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch.rectangle_cover_search`
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](MembershipParityFill.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/OddClassBoundaryFill](OddClassBoundaryFill.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/OrderedFillProbe](OrderedFillProbe.md)
