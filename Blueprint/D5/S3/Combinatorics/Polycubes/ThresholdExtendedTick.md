# Floored ticks through radius plus six

## Abstract

The real grouped score determines the exact tick through radius plus six axes.

**Theorem 1.1 (Equal floored ticks through radius plus six).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdExtendedTick.extended_threshold_equal_floored_tick`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdExtendedTick.extended_threshold_equal_floored_tick` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give the axes natural weights and quota and list the minimal winners in one complete nonempty order with at most two membership changes per axis. Let r be odd and at least three, k be at most r + 6, and D be a natural distance. The real grouped score has a maximum s. The grouped tick is the floor of (2(r + 1)D − kr + s) / 2 converted by Int.toNat.

A gap of two score units would force opposite parity optima with nested carriers. At k = r + 6 the private axes have total size two or four. Singleton private parts are already ruled out. With four, either the anchors leave one axis unused or their intersection consists of one axis. Deleting the unused axis preserves the selected winners, pair costs, row parities, and the two-change order. The resulting axis count is covered by the radius-plus-five theorem. With a common anchor axis the exchange obstruction excludes the remaining pairs.

For a wall-free rectangle, number the k bilateral axes by a bijection from Fin k. Use absolute margin gaps as weights. The positive aligned sign selects the larger margin and selects the right margin at a tie. For h equal to twice D minus the base capacity, the natural quota is the Int.toNat conversion of floor((h + total weight + 1) / 2). The minimal winners are feasible positive sets and cover all feasible positive sets by inclusion. Use one complete nonempty listing of these winners with at most two adjacent changes per occupied membership column for the real grouped score and the grid evaluator. Suppose the feasible sign family is nonempty, D is at least k, r is odd and at least three, and k is at most r + 6. If some tick is attainable at width r + 1 and distance D, let n be the least such tick. GroupedFillTick.rectangle_tick_eq identifies the grid evaluator with some n, so n is the real-score floor above for k at most r + 6.

**Theorem 1.2 (Restrict a tie away from an unused axis).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdExtendedTick.no_opposite_optima_with_missing_axis`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdExtendedTick.no_opposite_optima_with_missing_axis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the four witnesses omit an axis, retain the rows omitting that axis in their original order and drop the column. The restricted problem inherits the complete two-change order and the same tied minimum. An exclusion through the smaller dimension therefore rules out the original tie.

**Theorem 1.3 (The nested case at radius plus six).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdExtendedTick.next_width_nested_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdExtendedTick.next_width_nested_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

List all minimal winners of a natural-weight threshold in one complete nonempty order with at most two membership changes per axis. At odd radius at least three and exactly radius plus six axes, two row pairs attaining the same global minimum cost and drawn from opposite row-size parity classes cannot have the following arrangement. The first pair consists of distinct rows, its union is contained in the second pair's union, and its intersection strictly contains the second pair's intersection.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdExtendedTick.extended_threshold_equal_floored_tick`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdExtendedTick.next_width_nested_obstruction`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdExtendedTick.no_opposite_optima_with_missing_axis`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdBoundaryTick](ThresholdBoundaryTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCommonAxisRows](ThresholdCommonAxisRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairOptima](ThresholdPairOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdRelaxedTick](ThresholdRelaxedTick.md)
