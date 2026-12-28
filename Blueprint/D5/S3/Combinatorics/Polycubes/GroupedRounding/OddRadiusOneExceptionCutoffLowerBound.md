# A lower bound for the odd-radius period cutoff

## Abstract

Weighted rectangles in every dimension at least eight force a linear lower bound on the uniform odd-radius onset.

**Theorem 1.1 (A reachable witness in every dimension at least eight).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionCutoffLowerBound.physical_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionCutoffLowerBound.physical_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every k at least eight, there is a wall-free rectangle with k bilateral axes. Its left margins are one, its right margins are one plus the natural weights, and its distance is k plus the quota. The five cover rows generate the winning sets. One occupied membership pattern changes three times and every other pattern changes at most twice.

The timing error is the integer floor of the real-score time minus the least attainable tick. The smallest natural number r0 for which the error at r+4 equals the error at r for every odd r at least r0 is 2 times floor(k/2) minus six. The equality fails at the preceding odd radius.

The odd-block cover gives even dimensions. For an odd dimension, add an axis of weight 43 times the odd block size plus one and increase the quota by that weight. The extra axis belongs to every row and increases each optimal score by the radius. The exact grid tick and the floored real formula then change by the same amount. The least uniform cutoff for covers with one varying exceptional pattern remains open.

**Theorem 1.2 (Natural thresholds and reachable covers).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionCutoffLowerBound.natural_threshold_iff_reachable_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionCutoffLowerBound.natural_threshold_iff_reachable_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonempty cover on k axes generates an upward family of sets. That family is exactly the feasible positive-set family of some reachable rectangle with k bilateral axes and distance at least k if and only if it consists of the winning sets for natural weights and a natural quota.

The forward direction uses the same rectangle as the lower-bound witness. Its left margins are one, its right margins are one plus the corresponding weights, and its distance is k plus the quota. The full set reaches the quota because the cover is nonempty. Taking the larger margin on every axis then gives reachability.

In the reverse direction, take the absolute bilateral margin differences as weights. The signed threshold plus the total weight, halved and rounded up, gives the quota after truncation at zero. This equivalence concerns cover realizability.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionCutoffLowerBound.natural_threshold_iff_reachable_cover`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionCutoffLowerBound.physical_lower_bound`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](../GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OddBlockThresholdModel](OddBlockThresholdModel.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalGroupedScore](../IntervalGroupedScore.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](../IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/OrderedFillProbe](../OrderedFillProbe.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch](../ThresholdCoverSearch.md)
