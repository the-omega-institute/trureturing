# Even-radius floor with one exceptional group

## Abstract

At even radius one exceptional membership group preserves the floored tick.

The even radius makes all original offsets zero, so the offsets in the root orientation agree modulo four. Fix the exceptional group's normalized count to a nearest integer. Its coefficient in each row is two or negative two, hence each row loses at most one point. After fixing that count, the other columns are intervals and the height constraints have integer right-hand sides. The interval optimizer attains the optimum of that slice at integer counts. The actual grid maximum is thus at most one below the unrestricted real maximum. The tick base term and the grid score are even, so taking the floor after dividing the numerator by two gives the same tick.

**Theorem 1.1 (The exact even-radius tick with at most one exception).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedEvenExceptionalColumn.grouped_even_tick_with_at_most_one_exception`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedEvenExceptionalColumn.grouped_even_tick_with_at_most_one_exception` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a complete nonempty list of cover rows, with at most one occupied membership pattern changing more than twice. At even natural radius r and natural distance D, the grouped real score has a greatest value s and the evaluator returns the natural conversion of the floor of (2(r+1)D−kr+s)/2. If the cover consists of feasible positive sets and covers every feasible positive set by inclusion, the rectangular tick theorem identifies the result with the least attainable tick for a reachable wall-free rectangle with D≥k and an attainable tick at width r+1.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedEvenExceptionalColumn.grouped_even_tick_with_at_most_one_exception`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalGroupedScore](IntervalGroupedScore.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ParityScoreRounding](ParityScoreRounding.md)
