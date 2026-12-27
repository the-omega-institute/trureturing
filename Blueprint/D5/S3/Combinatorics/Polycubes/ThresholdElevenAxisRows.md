# An eleven-axis threshold obstruction

## Abstract

Threshold exchanges exclude a two-axis intersection gain at the eleven-axis boundary.

**Theorem 1.1 (Two gained intersection axes at radius three).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdElevenAxisRows.eleven_axis_two_gained_axes_excluded`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdElevenAxisRows.eleven_axis_two_gained_axes_excluded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take eleven axes and radius three. List all minimal winners of the same natural-weight threshold in one nonempty order with at most two membership changes per axis. Suppose every minimal-winner pair costs at least fourteen. Two odd-sized minimal winning anchors cover the axes and intersect in one axis. Two further minimal winners of size four cannot have an intersection consisting of the common anchor axis and two other distinct axes.

Compare the placements of the two gained axes. If they split across the anchors, a weight exchange in the appropriate anchor supplies a third row in the two-change comparison. If they lie in one anchor, direct exchanges or the corresponding replacement lead to the same order obstruction. The global lower bound forces the replacements to keep the necessary intersection axes.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdElevenAxisRows.eleven_axis_two_gained_axes_excluded`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdComplementRows](ThresholdComplementRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringTwoGain](ThresholdCoveringTwoGain.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
