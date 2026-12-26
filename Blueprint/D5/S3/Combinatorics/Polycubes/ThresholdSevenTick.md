# Floored ticks through radius plus seven

## Abstract

The real grouped score determines the exact tick through radius plus seven axes.

**Theorem 1.1 (Equal floored ticks through radius plus seven).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdSevenTick.threshold_equal_floored_tick_through_seven`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdSevenTick.threshold_equal_floored_tick_through_seven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give the axes natural weights and quota and list the minimal winners in one complete nonempty order with at most two membership changes per axis. Let r be odd and at least three, k be at most r + 7, and D be a natural distance. The real grouped score has a maximum s. The grouped tick is the floor of (2(r + 1)D − kr + s) / 2 converted by Int.toNat.

A two-unit score gap would force optimal pairs of opposite row-size parity. At k = r + 7 one unused axis reduces the problem to radius plus six. For covering anchors, a one-axis gain in the intersection leaves singleton private parts, two common anchor axes, or complementary anchors. The exchange arguments in the latter two cases contradict the two-change order. A two-axis gain occurs only at r = 3 and k = 10. In that case a triple exchange or a replacement contradicts the same order.

For a wall-free rectangle, number the k bilateral axes by a bijection from Fin k. Use absolute margin gaps as weights. The positive aligned sign selects the larger margin and selects the right margin at a tie. For h equal to twice D minus the base capacity, the natural quota is the Int.toNat conversion of floor((h + total weight + 1) / 2). The minimal winners are feasible positive sets and cover all feasible positive sets by inclusion. Use one complete nonempty listing of these winners with at most two adjacent changes per occupied membership column for the real grouped score and the grid evaluator. Suppose the feasible sign family is nonempty, D is at least k, r is odd and at least three, and k is at most r + 7. If some tick is attainable at width r + 1 and distance D, let n be the least such tick. GroupedFillTick.rectangle_tick_eq identifies the grid evaluator with some n, so n is the real-score floor above. The odd-radius range 3 ≤ r ≤ k − 8 remains open.

**Theorem 1.2 (No opposite-parity minimizing pair through radius plus seven).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdSevenTick.seven_axis_exclusion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdSevenTick.seven_axis_exclusion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At odd radius r at least three and with k at most r + 7, list all minimal winners in one complete nonempty two-change order for natural threshold weights and quota. If a natural target cost is a lower bound for every pair of minimal winners, two pairs whose rows have equal parity within each pair and opposite parity across pairs cannot both attain that target.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdSevenTick.seven_axis_exclusion`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdSevenTick.threshold_equal_floored_tick_through_seven`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdBoundaryTick](ThresholdBoundaryTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdComplementRows](ThresholdComplementRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdExtendedTick](ThresholdExtendedTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairOptima](ThresholdPairOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdRelaxedTick](ThresholdRelaxedTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes](ThresholdSevenCommonAxes.md)
