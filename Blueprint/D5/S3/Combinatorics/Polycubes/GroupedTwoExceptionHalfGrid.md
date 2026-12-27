# Half-grid certificates with two exceptional groups

## Abstract

Half-grid certificates for a two-point score gap above the integer optimum.

The shared gap theorem gives a half-grid witness. At radius two the doubled group counts can be split among the axes of each group, with each axis taking a value of zero, one, or two.

**Theorem 1.1 (Half-integral counts attain the threshold at a two-point gap).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionHalfGrid.half_grid_of_two_point_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionHalfGrid.half_grid_of_two_point_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a complete nonempty cover order at even radius. Choose two distinct occupied membership patterns and require every other pattern to change at most twice. If the grouped grid optimum is p and a real score threshold s is feasible with s at least p plus two, there are integer doubled counts within the doubled group capacities whose half-counts give a score of at least s on every row.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionHalfGrid.half_grid_of_two_point_gap`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionGap](GroupedTwoExceptionGap.md)
