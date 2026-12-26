# Evaluating the Exact Fill Tick from Cover Rows

## Abstract

An integer score table recovers the earliest full tick from a supplied feasible cover.

**Definition 1.1 (The signed row coefficient).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedFillTick.rowSign`

*Formalization.* `D5/S3/Combinatorics/Polycubes/GroupedFillTick.rowSign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A listed row receives coefficient one if it occurs in the supplied membership pattern and negative one otherwise.

**Theorem 1.2 (Occupied patterns partition the numbered axes).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedFillTick.sum_axesAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedFillTick.sum_axesAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any family of subsets of the finite numbered axes, the sum of the numbers of axes in each occupied membership pattern equals the total number of axes.

**Theorem 1.3 (The grouped score table returns the least attainable tick).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedFillTick.rectangle_tick_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedFillTick.rectangle_tick_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a reachable wall-free whole-block rectangle with nearest distance at least the bilateral-axis count. Supply a nonempty cover of feasible positive sets that includes a subset of every feasible positive set in the given axis numbering. The evaluator takes an enumeration that includes every cover row.

The least aggregate in a membership group is its size times the radius parity. Add twice a bounded integer to this aggregate. The signs of the group in the enumerated rows form a column. The row-score vector is a fixed parity offset plus twice a sum of permitted column multiples.

Start the table at zero. A group update counts reachable predecessors along its signed column in a sliding window. The first row coordinate orders the cells so the preceding count is available in either direction. A positive count marks a reachable point. Maximizing the minimum row score over these points gives the original parity-grid optimum.

The least-tick identity converts the optimum to the returned tick. For k axes and m enumerated rows, the table contains one entry per integer point in the m-coordinate box of radius k times the integer part of half the radius. Each group scans exactly that many cells, independently of its window length. Arithmetic bit complexity and measured running time are separate.

**Theorem 1.4 (Four singleton rows return tick seven at width two).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedFillTick.four_singletons_tick_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedFillTick.four_singletons_tick_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The supplied cover of four axes contains each singleton. The coarse distance is five and the radius is one. Left margins one and right margins two give unit gaps and quota one, so the four singletons are precisely the minimal feasible sets. All parity aggregates are one. Every row score is minus two, and the tick formula gives seven.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedFillTick.four_singletons_tick_two`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedFillTick.rectangle_tick_eq`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedFillTick.rowSign`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedFillTick.sum_axesAt`
- Dependency: [D5/S3/Combinatorics/Polycubes/ComplementaryFillShift](ComplementaryFillShift.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](MembershipParityFill.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoverSearch](ThresholdCoverSearch.md)
