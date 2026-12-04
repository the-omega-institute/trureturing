# Contact cancellation for independent weights

## Abstract

Independent coordinate weights force minimum-distance contact cancellation.

**Theorem 1.1 (Signed cancellation inside each contact cell).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Weighted/Q9WeightedMinimumDistanceOperator.minimum_distance_contact_cell_cancels_of_weights`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Weighted/Q9WeightedMinimumDistanceOperator.minimum_distance_contact_cell_cancels_of_weights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ridge is a word of distinct coordinate axes, and every pair from the two supports is separated by at least one more than its length. The first vector is nonzero exactly on the chosen parity of the first support; the second is nonzero exactly on the opposite of the ridge endpoint parity in the second support. Each weighted image vanishes outside its respective support.

The two weight assignments agree on the other active extensions of the ridge. They have different squared weights on the chosen axis. Weights on inactive axes are arbitrary.

Compare the two exterior equations on one coordinate cell and on its image under the chosen flip. Applying the flip twice multiplies the same cell sum by each of the two squared weights. Their difference forces the signed contact sum to vanish.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Weighted/Q9WeightedMinimumDistanceOperator.minimum_distance_contact_cell_cancels_of_weights`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9MinimumDistanceOperator](../Q9MinimumDistanceOperator.md)
