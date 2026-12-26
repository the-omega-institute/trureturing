# Two-change cover orders and cyclic neighbors

## Abstract

Two-row membership sides determine the existence of a two-change cover order.

**Definition 1.1 (Rows on one side of a membership mask).**

Lean statement: `D5/S3/Combinatorics/Polycubes/TwoChangeCoverOrder.membershipSide`

*Formalization.* `D5/S3/Combinatorics/Polycubes/TwoChangeCoverOrder.membershipSide` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an occupied membership mask and a Boolean value, take the cover rows whose membership bit in that mask has that value.

**Definition 1.2 (The graph of forced cyclic neighbors).**

Lean statement: `D5/S3/Combinatorics/Polycubes/TwoChangeCoverOrder.forcedNeighbors`

*Formalization.* `D5/S3/Combinatorics/Polycubes/TwoChangeCoverOrder.forcedNeighbors` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use every cover row as a vertex. Two distinct rows are adjacent if some occupied mask has a membership side consisting of exactly those two rows. A mask with two rows on each side contributes both pairs.

**Theorem 1.3 (A degree and cycle criterion for two-change orders).**

Lean statement: `D5/S3/Combinatorics/Polycubes/TwoChangeCoverOrder.grouped_two_change_order_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/TwoChangeCoverOrder.grouped_two_change_order_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the cover contain at least three rows. Assume that every occupied membership mask has a side with at most two rows. There is a bijective linear order of the rows in which every membership bit changes at most twice if and only if the forced-neighbor graph has degree at most two at each vertex and is either acyclic or a cycle on all the cover rows.

On closing the order into a circle, each mask has equally many entries and exits. The closing edge adds at most one change, so the bound of two is equivalent for the linear order and the circle. A side of size zero or one imposes no restriction. A side of size two has two exits unless its rows are cyclic neighbors, in which case it has one.

Every forced edge must belong to the candidate circle. A cycle of forced edges uses both incident circle edges at each of its rows and therefore covers the entire circle. In the acyclic case, connect endpoints of different components while preserving degree at most two. A maximal such extension is a spanning path, which can be closed into a circle.

The criterion tests whether the cover rows of the grouped fill evaluator can be ordered to use the integer root-height result. The five-row cover in Quantum Geometry §38.48.2 requires four distinct neighbors of the row containing axes zero, one, and four, so it has no such order. [Source chapter](https://github.com/the-omega-institute/trureturing-books/blob/b17058b770e877578c98533dde548273c8f5e183/books/quantum-geometry/en/ch38-s48-s02-frozen-anchors-elevator-and-renormalization.md#L834).

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/TwoChangeCoverOrder.forcedNeighbors`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/TwoChangeCoverOrder.grouped_two_change_order_iff`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/TwoChangeCoverOrder.membershipSide`
- Dependency: [D5/S3/Combinatorics/Graph/LinearForests/TreePathCuts](../Graph/LinearForests/TreePathCuts.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
