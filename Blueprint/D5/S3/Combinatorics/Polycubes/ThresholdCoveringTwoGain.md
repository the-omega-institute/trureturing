# Two gains with singleton private parts

## Abstract

Covering anchors exclude a two-axis gain when each witness has a single private axis.

**Theorem 1.1 (Two gains with a single private axis per row).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdCoveringTwoGain.covering_two_gains_with_singleton_private_parts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdCoveringTwoGain.covering_two_gains_with_singleton_private_parts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. Let r be odd with r at least three. Two minimal winning anchors cover k axes with common core K, where k=|K|+2r+4. Two minimal winners of size |K|+3 intersect in K and two distinct additional axes. If the first anchor size has the opposite parity and every pair costs at least (r+1)|K|+2r+4, the witnesses cannot occur. The global bound forces sufficiently large anchors. Crossed replacements deal with the split placement of the two gains; a weight trade covers the same-anchor placement.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdCoveringTwoGain.covering_two_gains_with_singleton_private_parts`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdComplementRows](ThresholdComplementRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
