# Which covers come from reachable rectangles?

## Abstract

Natural thresholds characterize the nonempty upward families of reachable rectangles.

**Theorem 1.1 (Natural thresholds and reachable covers).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/ReachableThresholdCover.natural_threshold_iff_reachable_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/ReachableThresholdCover.natural_threshold_iff_reachable_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a nonempty family of rows on k axes generate all sets that contain a row. This upward family is exactly the feasible positive-set family of some reachable rectangle with k bilateral axes and distance at least k if and only if it consists of the winning sets for natural weights and a natural quota.

From weights and quota, take each left margin to be one, each right margin to be one plus its weight, and the distance to be k plus the quota. Every axis is bilateral. Since the cover is nonempty, the full set reaches the quota, and choosing the larger margin on each axis makes the rectangle reachable.

In the reverse direction, use the absolute bilateral margin differences as the weights. Add their total to the signed threshold, divide by two, round up, and truncate at zero to obtain the natural quota. The equivalence classifies cover realizability and leaves the least uniform odd-radius cutoff open.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/ReachableThresholdCover.natural_threshold_iff_reachable_cover`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](../IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch](../ThresholdCoverSearch.md)
