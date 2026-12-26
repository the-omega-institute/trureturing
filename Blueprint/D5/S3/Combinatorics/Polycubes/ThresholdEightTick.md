# Floored ticks through radius plus eight

## Abstract

The real grouped score determines the exact odd-radius tick through radius plus eight axes.

**Theorem 1.1 (Exclusion of opposite-parity minima through eight extra axes).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdEightTick.eight_axis_exclusion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdEightTick.eight_axis_exclusion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. For odd r≥3, k≤r+8, and a global pair-cost lower bound, there are no two minimal-winner pairs, each internally of one row-size parity and of opposite parities to each other, that both attain the bound.

**Theorem 1.2 (Equal floored ticks through radius plus eight).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdEightTick.threshold_equal_floored_tick_through_eight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdEightTick.threshold_equal_floored_tick_through_eight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give the axes natural weights and quota and list all minimal winners in one complete nonempty order with at most two membership changes per axis. If r is odd and at least three, k is at most r + 8, and D is a natural distance, the real grouped score has a greatest value s. The grouped tick is the floor of (2(r + 1)D − kr + s) / 2 converted by Int.toNat.

A two-unit loss forces global minima in the two row-size parities. Reduce to nested unions by crossing the witness pairs. An unused axis leaves the previous width. For covering anchors the carrier count gives separate cases for singleton private parts, three common axes, one common axis, and the eleven-axis case at r = 3 with two gained axes. Weight exchanges and the two-change order exclude the corresponding ties.

For a wall-free rectangle, use the absolute margin gaps and the natural quota given by the Int.toNat conversion of floor((2D − base capacity + total weight + 1) / 2). The positive aligned sign selects the larger margin and selects the right margin at a tie. With a nonempty feasible sign family and D at least the number k of bilateral axes, the minimal winners give an inclusion cover. Use one complete nonempty two-change listing of these winners. If width r + 1 has an attainable tick at D, the rectangle tick identity makes the grouped value the least attainable tick.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdEightTick.eight_axis_exclusion`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdEightTick.threshold_equal_floored_tick_through_eight`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdEightSingleAxis](ThresholdEightSingleAxis.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdElevenAxisRows](ThresholdElevenAxisRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdExtendedTick](ThresholdExtendedTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairOptima](ThresholdPairOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdRelaxedTick](ThresholdRelaxedTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes](ThresholdSevenCommonAxes.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdSevenTick](ThresholdSevenTick.md)
