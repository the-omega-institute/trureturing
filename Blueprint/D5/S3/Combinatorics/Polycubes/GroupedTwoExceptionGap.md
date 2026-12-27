# Midpoint counts with two exceptional groups

## Abstract

Midpoint counts, half-grid certificates and tight rows at a two-point score gap.

At even radius the original row offsets vanish and the root-oriented offsets differ by multiples of four. Round just the two exceptional normalized counts. The other columns form intervals, so an integral interval optimizer attains the optimum on the fixed slice. Each rounded count costs at most one point per row because its coefficient is two or negative two. A smaller total loss would give an integer score above the known grid optimum. Thus both exceptional counts lie exactly halfway between adjacent integers.

Keep those two values fixed and double the counts and offsets of the interval problem. Its right-hand sides and capacities are now integers, so an integral optimizer preserves the doubled score. Halving and undoing the root orientation gives a half-grid certificate. At radius two the doubled count of a group lies between zero and twice the number of axes in the group, so it can be distributed among its axes with each axis taking one of zero, one, and two. This reduces the search for a two-point gap at radius two to finite half-grid feasibility for each fixed cover.

**Theorem 1.1 (Every feasible probe has midpoint counts at a two-point gap).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionGap.midpoints_and_half_grid_of_two_point_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionGap.midpoints_and_half_grid_of_two_point_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a complete nonempty cover order at even radius. Choose two distinct occupied membership patterns and require every other pattern to change at most twice. If the grouped grid optimum is p and a real score threshold s is feasible with s at least p plus two, both exceptional counts of every feasible probe are halfway between consecutive integers. There also exist integer doubled counts within the doubled group capacities whose half-counts give a score of at least s on every row.

**Theorem 1.2 (Each pair of exceptional bits occurs at a tight row).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionGap.tight_exception_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionGap.tight_exception_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the same complete row order, even radius and two distinct exceptional occupied patterns as above. For any feasible count vector at a threshold at least two points above the grid optimum, each of the four specified membership pairs occurs in a row whose score is exactly the threshold.

For a specified pair, choose the nearest integer corner that makes those two bits adverse. Each of the other membership pairs keeps or increases its score. If every row with the specified pair had strict slack, the minimum over the finitely many rows after rounding would be strictly above the threshold minus two. Optimizing on the integer fixed slice would then beat the grid optimum.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionGap.midpoints_and_half_grid_of_two_point_gap`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionGap.tight_exception_rows`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalGroupedScore](IntervalGroupedScore.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
