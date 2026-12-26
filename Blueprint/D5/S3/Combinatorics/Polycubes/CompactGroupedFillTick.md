# Exact Fill Ticks from Row Differences

## Abstract

A table of row differences evaluates the same least fill tick with fewer score coordinates.

**Theorem 1.1 (The compact score table preserves the tick and bounds visits).**

Lean statement: `D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick.compact_rectangle_tick_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick.compact_rectangle_tick_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Enumerate every member of a nonempty cover. The two evaluators agree for any such enumeration. The original tick theorem supplies the attainability interpretation when the cover is feasible for the stated rectangle.

Orient each signed column to make its first entry positive. A reversed column contributes a fixed offset and uses the complement of its bounded multiplicity. Each half difference from the first row then changes by zero or one per unit. Keep only the greatest reachable first-row coordinate for each difference vector. At a fixed difference vector, increasing that coordinate increases every row score.

For each nonzero difference step, partition the box into lines parallel to the step. Subtract the old height from its position and take the clipped window minimum on each line. Subtracting this value from the new position gives the greatest predecessor height plus its legal step count.

Let Q be the number of bilateral axes times the integer part of half the radius. For m plus one enumerated rows the box has (Q + 1) to the power m positions. A nonzero group uses four passes over the partitioned lines, one directory and one output pass over the box. A zero difference step adds the capacity at each stored state in one pass. The bound includes initialization and one final read of each height. Group construction, index generation, collection and reduction of candidate scores, coordinate work, and integer bit costs are accounted for separately.

**Theorem 1.2 (The compact evaluator returns tick seven for the four singletons).**

Lean statement: `D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick.four_singletons_tick_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick.four_singletons_tick_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four singleton rows at coarse distance five and width two give the same tick as the original table. Here the radius is one and the difference box consists of the zero vector.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick.compact_rectangle_tick_spec`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick.four_singletons_tick_two`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/RemainderFillCost](RemainderFillCost.md)
