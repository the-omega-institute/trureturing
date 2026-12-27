# The short-witness exchange for split gains

## Abstract

A short witness forces an axis to remain in a winning anchor replacement.

**Theorem 1.1 (Split gains with a balanced short witness).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdBalancedPrivateRows.split_gains_with_a_balanced_short_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdBalancedPrivateRows.split_gains_with_a_balanced_short_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a complete nonempty list of minimal natural threshold winners with at most two membership changes per axis. Choose two covering winners with common axes K and two witness winners sharing K and two distinct gained axes, one on each anchor. The short witness meets each anchor in |K|+2 axes. Require positive radius and, for both anchors, their size plus the short witness size plus the radius to be at most k+|K|. Every pair of minimal winners, including repeats, has cost at least k+r|K|. The comparison of the two gain weights selects an anchor for a nondecreasing exchange. The pair-cost bound forces a minimal winner in the replacement to retain the short witness’s private axis on that anchor. Its incidences with the two witnesses contradict the order.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdBalancedPrivateRows.split_gains_with_a_balanced_short_witness`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdComplementRows](ThresholdComplementRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringExchanges](ThresholdCoveringExchanges.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
