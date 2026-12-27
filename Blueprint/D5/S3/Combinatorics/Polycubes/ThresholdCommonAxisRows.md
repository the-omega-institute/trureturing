# Covering threshold anchors with one common axis

## Abstract

A single common anchor axis constrains small minimal winners.

**Theorem 1.1 (One shared anchor axis excludes the opposite parity).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdCommonAxisRows.common_axis_boundary_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdCommonAxisRows.common_axis_boundary_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two minimal winning anchors cover the axes with exactly one common axis. The radius is positive, the axis count is the radius plus six, and every minimal-winner pair has cost at least k + r. Two further minimal winners cannot both contain the anchor intersection, share exactly two axes, have four private axes in total, and have row-size parity opposite to both anchors. The same complete two-change listing is used for all of the rows.

When both further rows have size four, remove the common anchor axis to get two triples. If the private axes of the triples have the same distribution across the two anchor sides, one of two crossed triples wins at the reduced quota. It lifts to a third minimal winner. If the distributions differ, a winning direct exchange also lifts. If that exchange loses, a larger anchor replacement wins. The pair-cost minimum forces a minimal winner inside the replacement to retain the common axis, since omitting it leaves at most one shared axis with a given row and leaves an axis outside their union. In each case three pairwise incomparable rows contradict the covering-anchor comparison.

For sizes three and five, the smaller row contains the common anchor axis and one private axis from each side. A comparison with another minimal winner containing the common axis forces equality with the smaller row or an anchor. The weight exchange gives either a proper winning subset of the larger row or a third minimal winner that retains the common axis by the pair-cost minimum and is incomparable with both given rows.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdCommonAxisRows.common_axis_boundary_obstruction`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdComplementRows](ThresholdComplementRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringExchanges](ThresholdCoveringExchanges.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
