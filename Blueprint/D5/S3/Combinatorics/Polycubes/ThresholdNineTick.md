# Floored ticks through radius plus nine

## Abstract

The grouped real score determines the exact odd-radius tick through nine extra axes.

**Theorem 1.1 (No opposite-parity minimum-cost pairs through nine extra axes).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdNineTick.nine_axis_exclusion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdNineTick.nine_axis_exclusion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a complete nonempty listing of minimal winners of a natural-weight threshold with at most two changes per axis. For odd r at least three and k≤r+9, there cannot be a global minimum pair of carrier cost in each row-size parity. This exclusion supplies the smaller-width cases of the ten-extra-axis argument.

**Theorem 1.2 (Equal floored ticks through radius plus nine).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdNineTick.threshold_equal_floored_tick_through_nine`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdNineTick.threshold_equal_floored_tick_through_nine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. If r is odd and at least three and k≤r+9, the real grouped score has an attained greatest value s. At natural distance D the grouped evaluator gives the natural conversion of the floor of (2(r+1)D−kr+s)/2. A loss of two requires opposite-parity global minima. A missing axis reduces the width. The covering case splits between one gain, two gains with singleton private parts, and the complementary twelve-axis case. In a wall-free rectangle with k bilateral axes, use absolute margin gaps as weights and the natural conversion of floor((2D − base capacity + total weight + 1)/2) as quota. The positive aligned sign selects the larger margin and selects the right margin at a tie. Require a nonempty feasible sign family, D at least k, a complete two-change order of the minimal positive sets and an attainable tick at width r+1. The rectangle identity then gives the least attainable tick. The remaining odd range for this proof is 3≤r≤k−10.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdNineTick.nine_axis_exclusion`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdNineTick.threshold_equal_floored_tick_through_nine`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringOneGain](ThresholdCoveringOneGain.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringTwoGain](ThresholdCoveringTwoGain.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdEightTick](ThresholdEightTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairOptima](ThresholdPairOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdRelaxedTick](ThresholdRelaxedTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdTwelveAxisRows](ThresholdTwelveAxisRows.md)
