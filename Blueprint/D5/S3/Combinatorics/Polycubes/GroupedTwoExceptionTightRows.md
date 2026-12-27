# Tight rows with two exceptional groups

## Abstract

Tight rows constrain all four membership pairs at a two-point score gap.

**Theorem 1.1 (Each pair of exceptional bits occurs at a tight row).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionTightRows.tight_exception_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionTightRows.tight_exception_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take an even radius and a complete nonempty row order. Choose two distinct occupied membership patterns and require every other pattern to change at most twice between adjacent rows. For any feasible count vector at a real threshold at least two points above the exact grouped grid optimum, each of the four specified membership pairs occurs in a row whose score is exactly the threshold.

The two exceptional counts are midpoints. For a specified pair, choose the nearest integer corner that lowers its rows by two points. The other pairs keep or increase their scores. If every row with that pair had strict slack, the minimum after rounding would be strictly above the threshold minus two. The integer optimizer on the fixed slice would then beat the grid optimum.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionTightRows.tight_exception_rows`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionGap](GroupedTwoExceptionGap.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalGroupedScore](IntervalGroupedScore.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
