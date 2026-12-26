# Covering threshold anchors with two common axes

## Abstract

Threshold exchanges constrain ties when the covering anchors share two axes.

**Theorem 1.1 (A singleton private part at a shared core).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.smaller_witness_at_a_common_core`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.smaller_witness_at_a_common_core` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. Let two minimal winning anchors cover k axes and share K. A minimal winner of size |K|+2 and a larger minimal winner of the same row-size parity intersect in K and one additional axis. If both anchors have the opposite parity and all minimal-winner pairs cost at least k+r|K|, the witnesses cannot occur.

**Theorem 1.2 (Two shared anchor axes exclude opposite-parity minimizing pairs).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.two_common_axes_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.two_common_axes_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

List all minimal winners of a natural-weight threshold in one complete nonempty order with at most two membership changes per axis. The radius r is positive and k equals r + 7. Two minimal winning anchors cover all k axes and share exactly two. Every pair of minimal winners has cost at least k + 2r. Two further minimal winners whose intersection is the common anchor axes plus one new axis cannot have sizes summing to ten and share a row-size parity opposite to both anchors.

The smaller-union rows must have sizes four and six, six and four, or five and five. Exchanges either produce a smaller winner than the assumed global minimum permits or supply a third minimal winner. The replacement argument keeps the shared anchor axes by the same cost bound. The three disagreement sets are pairwise incomparable, contradicting the five-row comparison.

**Theorem 1.3 (The covering-anchor exchange with a shared core).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.four_private_axes_with_common_core_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.four_private_axes_with_common_core_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a complete nonempty two-change listing of all minimal winners of a natural-weight threshold. Two minimal winners cover the k axes and have common core K. The positive radius r satisfies k = r + |K| + 5, and each minimal-winner pair costs at least k + r|K|. Suppose two other minimal winners intersect in K and one additional axis outside K. If their row sizes sum to 2|K| + 6, they cannot share a parity opposite to both anchors. The same inequalities govern the exchange because the global pair bound preserves each common axis in the required replacement.

**Theorem 1.4 (A small row and a larger companion with the same core).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.three_seven_single_core_exclusion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.three_seven_single_core_exclusion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the same complete two-change order, suppose two minimal winning anchors cover the axes with common core K and every minimal-winner pair costs at least k + r|K|. Two further minimal winners intersect in K plus one axis outside K, and their sizes are |K| + 2 and |K| + 6. Their common row-size parity cannot be opposite to the parities of both anchors.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.four_private_axes_with_common_core_obstruction`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.smaller_witness_at_a_common_core`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.three_seven_single_core_exclusion`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes.two_common_axes_obstruction`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdComplementRows](ThresholdComplementRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringExchanges](ThresholdCoveringExchanges.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
