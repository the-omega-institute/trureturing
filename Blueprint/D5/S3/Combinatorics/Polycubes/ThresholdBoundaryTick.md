# Floored ticks at the next odd-radius boundary

## Abstract

The real grouped score determines the exact floored tick through radius plus five axes.

**Theorem 1.1 (Parity of minimum-cost pairs through radius plus five).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdBoundaryTick.boundary_threshold_excludes_opposite_pairs`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdBoundaryTick.boundary_threshold_excludes_opposite_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A complete two-change order of minimal winners excludes two globally least-cost pairs, each internally of one row-size parity, whose parities are opposite. The radius is odd and at least three and the axis count is at most the radius plus five.

**Theorem 1.2 (Equal floored ticks through radius plus five).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdBoundaryTick.boundary_threshold_equal_floored_tick`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdBoundaryTick.boundary_threshold_equal_floored_tick` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give the axes natural weights and quota. Take a complete nonempty listing of minimal winners with at most two changes in each occupied membership column. For odd radius r at least three, axis count k at most r + 5 and natural distance D, the real grouped score has a maximum s. The grouped evaluator returns the floor of (2(r + 1)D − kr + s) / 2 converted by Int.toNat.

If opposite-parity minimizing pairs exist, choose two with maximum overlap of their unions and intersections. Their carriers are oppositely nested. Each axis lost from the intersection costs one radius in the equality of pair costs. With k = r + 5, the intersection loses one axis. The two private row sizes have even sum and that sum is two or four. The twin-row obstruction excludes two. With four, the axes are exhausted, the second pair is complementary, and the first pair has sizes two and four or two triples. The complementary-anchor obstruction excludes both.

For margins L and R indexed by Fin d, number the k bilateral axes by a bijection from Fin k. Align each feasible sign so that positive selects the larger margin, choosing the right margin at a tie. Take the absolute margin gaps as weights. If h is twice the distance D minus the base capacity, the natural quota is the Int.toNat conversion of floor((h + total weight + 1) / 2). The minimal winners cover the positive sets of the aligned feasible signs by inclusion. Use this cover and a single complete listing with at most two adjacent changes per occupied column for both IntervalGroupedScore.realScores and GroupedFillTick.rectangleTick. Suppose the sign family is nonempty, D is at least k, and r is odd with r at least three and k at most r + 5. For a tick n that is attainable at width r + 1 and distance D and is least among such ticks, GroupedFillTick.rectangle_tick_eq identifies the evaluator with some n. The same n is therefore the real-score floor above.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdBoundaryTick.boundary_threshold_equal_floored_tick`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdBoundaryTick.boundary_threshold_excludes_opposite_pairs`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdComplementRows](ThresholdComplementRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairOptima](ThresholdPairOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdRelaxedTick](ThresholdRelaxedTick.md)
