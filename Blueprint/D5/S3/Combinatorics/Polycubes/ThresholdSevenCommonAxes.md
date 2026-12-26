# Covering threshold anchors with two common axes

## Abstract

Threshold exchanges constrain ties when the covering anchors share two axes.

**Theorem 1.1 (Two shared anchor axes exclude opposite-parity minimizing pairs).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.two_common_axes_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.two_common_axes_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

List all minimal winners of a natural-weight threshold in one complete nonempty order with at most two membership changes per axis. The radius r is positive and k equals r + 7. Two minimal winning anchors cover all k axes and share exactly two. Every pair of minimal winners has cost at least k + 2r. Two further minimal winners whose intersection is the common anchor axes plus one new axis cannot have sizes summing to ten and share a row-size parity opposite to both anchors.

The smaller-union rows must have sizes four and six, six and four, or five and five. Exchanges either produce a smaller winner than the assumed global minimum permits or supply a third minimal winner. The replacement argument keeps the shared anchor axes by the same cost bound. The three disagreement sets are pairwise incomparable, contradicting the five-row comparison.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.two_common_axes_obstruction`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdComplementRows](ThresholdComplementRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
