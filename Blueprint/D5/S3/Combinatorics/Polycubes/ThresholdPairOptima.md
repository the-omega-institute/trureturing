# The radius bound for opposite-parity minimizing pairs

## Abstract

For a complete two-change listing of minimal threshold winners and odd radius at least three, opposite-parity minimizing pairs require at least radius plus five axes.

**Theorem 1.1 (A bound on nested pairs bounds all opposite parity optima).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdPairOptima.lower_bound_for_opposite_parity_minimal_winner_pairs`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdPairOptima.lower_bound_for_opposite_parity_minimal_winner_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural weights and quota, a complete two-change listing and odd radius at least three, assume opposite parity optimal pairs exist. Any common lower bound on the axis count that applies to oppositely nested optimal pairs then holds for this listing.

**Definition 1.2 (Tied pairs in opposite parity classes).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdPairOptima.oppositeParityPairsAtCost`

*Formalization.* `D5/S3/Combinatorics/Polycubes/ThresholdPairOptima.oppositeParityPairsAtCost` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Four subsets of the finite numbered axes are minimal winners for given natural weights and quota. The first and third rows and the second and fourth rows form two pairs, both with the given cost at the specified natural radius. The two rows within each pair have the same size parity. These parities differ between the pairs.

**Theorem 1.3 (Opposite-parity optima force a large axis set).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdPairOptima.small_radius_for_opposite_parity_minimal_winner_pairs`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdPairOptima.small_radius_for_opposite_parity_minimal_winner_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give the axes natural weights and quota. Assume a complete nonempty listing of minimal winners with at most two changes per axis. At odd radius at least three, if two pairs in opposite parity classes attain the global minimum pair cost, then the axis count is at least radius plus five.

The four-point inequality bounds the sum of the sorted cyclic diagonal costs by the sum for either other pairing. Mixed-parity pairs cost strictly more than the common optimum, so the original pairs must cross. Among all such optima choose two pairs with maximum overlap of their unions and intersections. The allowed exchanges force both comparisons to be nested. Equal carriers and the small-axis case of unequal carriers are then excluded by the threshold obstructions.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdPairOptima.lower_bound_for_opposite_parity_minimal_winner_pairs`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdPairOptima.oppositeParityPairsAtCost`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdPairOptima.small_radius_for_opposite_parity_minimal_winner_pairs`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
