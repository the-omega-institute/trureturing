# Unions and intersections of optimal threshold row pairs

## Abstract

Threshold weights and a two-change row order obstruct prescribed intersections and unions.

**Definition 1.1 (Cost of two rows).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.carrierCost`

*Formalization.* `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.carrierCost` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For two subsets of the finite numbered axes and a natural radius, add their union size to the radius times their intersection size.

**Definition 1.2 (Agreement between two pairs).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.carrierOverlap`

*Formalization.* `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.carrierOverlap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For two pairs of subsets of the finite numbered axes, count the axes in both pair unions and add the number in both pair intersections.

**Theorem 1.3 (Equal unions and intersections are impossible).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.equal_pair_carriers_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.equal_pair_carriers_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give the finite axes natural weights and a quota. Under a complete nonempty listing of the minimal winning sets with at most two changes per membership column, there cannot be four distinct minimal winners whose opposite pairs have the same union and the same intersection. The common core and four disjoint nonempty blocks would otherwise force two losing sets with the same total weight as two winning sets.

**Theorem 1.4 (A weight-improving exchange preserves the optimum).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.stronger_axis_increases_carrier_overlap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.stronger_axis_increases_carrier_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At positive radius, let the first pair be globally minimizing among minimal winners. Replace one axis of its first row by an absent axis with at least as much weight. Require one of two cases. Both axes are absent from the second row, with the removed axis outside the other pair's union and the new axis inside it. Or both axes belong to the second row, with the removed axis outside the other pair's intersection and the new axis inside it. Then the replacement row is again minimal winning, with unchanged size and cost, and the two pairs' overlap increases by one.

**Theorem 1.5 (The axis count for oppositely nested pairs).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.threshold_narrow_radius_for_nested_pair_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.threshold_narrow_radius_for_nested_pair_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under a complete nonempty two-change listing of minimal winners, take four minimal winning rows, with distinct rows in the first pair. The first union is contained in the second union and the second intersection is a proper subset of the first intersection. Suppose the pair costs agree, the first pair has equal row-size parities, and both rows of the second pair have the opposite parity. For each natural radius at least three, there are at least radius plus five axes.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.carrierCost`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.carrierOverlap`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.equal_pair_carriers_impossible`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.stronger_axis_increases_carrier_overlap`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers.threshold_narrow_radius_for_nested_pair_gap`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](IntervalThresholdObstruction.md)
