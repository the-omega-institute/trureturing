# Covering anchors with one common axis

## Abstract

Threshold exchanges rule out the remaining tied pairs with a single shared anchor axis.

**Theorem 1.1 (Opposite-parity minima with one common anchor axis).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdEightSingleAxis.wide_pair_single_common_axis_excluded`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdEightSingleAxis.wide_pair_single_common_axis_excluded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

List all minimal winners for natural weights and quota in one nonempty order with at most two membership changes per axis. Let r be positive and k equal r + 8. Two minimal winning anchors cover the axes and intersect in one axis. Every pair of minimal winners has cost at least k + r. Two further minimal winners share the common anchor axis and one other axis. If their sizes are both at least four and sum to ten, their equal row-size parity cannot be opposite to both anchors.

When both witness rows have private axes on both anchor sides, exchange a private axis from the side containing the shared witness axes. One crossed row wins by conservation of the weight sums. The pair-cost bound forces its minimal winner to keep the inserted axis and both shared axes. When the private parts lie on one side, two winning replacements supply distinct inserted axes, or a replacement using an unused axis of the opposite anchor gives the third incomparable row.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdEightSingleAxis.wide_pair_single_common_axis_excluded`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdComplementRows](ThresholdComplementRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringExchanges](ThresholdCoveringExchanges.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
