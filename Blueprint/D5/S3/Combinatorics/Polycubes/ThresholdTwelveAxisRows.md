# The twelve-axis two-gain case

## Abstract

Complementary anchors exclude the remaining two-axis gain at twelve axes.

**Theorem 1.1 (Two gains with complementary anchors at twelve axes).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdTwelveAxisRows.complementary_twelve_excludes_two_gains`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdTwelveAxisRows.complementary_twelve_excludes_two_gains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. Take twelve axes and r=3. Let two complementary minimal winning anchors have row-size parity opposite to that of two further minimal winners, each of size at least three and with sizes summing to eight. If their intersection has exactly two distinct axes and every minimal-winner pair has cost at least twelve, those witnesses cannot occur. A size-three witness contradicts the pair-cost bound against the two disjoint anchors. Otherwise both witnesses have size four, and exchanges resolve the split and same-anchor placements.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdTwelveAxisRows.complementary_twelve_excludes_two_gains`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdComplementRows](ThresholdComplementRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringExchanges](ThresholdCoveringExchanges.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
