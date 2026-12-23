# One-vertex augmentation

## Abstract

A partial tree with no admissible one-vertex extension constrains the outside vertex's old neighbors.

**Definition 1.1 (The edge degree bound).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.AdjacentDegreeBound`

*Formalization.* `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.AdjacentDegreeBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each edge of T, the sum of the degrees of its two endpoints in T is at most k + 2.

**Theorem 1.2 (Every old neighbor has a tight edge).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.attach_forces_tight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.attach_forces_tight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose no tree on the old vertices and the outside vertex satisfies the edge bound in the ambient graph. If the outside vertex is adjacent in that graph to an old vertex s, then s has a tree neighbor u with tree-degree sum k + 2. Attaching at s would otherwise preserve the edge bound.

**Theorem 1.3 (The old-neighbor bound).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.mul_card_neighbors_le_of_no_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.mul_card_neighbors_le_of_no_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the tree has p vertices, maximum degree at most k, and no permitted extension in the graph on its vertices and one new vertex, then k times the number of old neighbors of the new vertex is at most p − 1. Hall's theorem matches the low-degree old neighbors to distinct tight neighbors.

**Theorem 1.4 (Rerouting a leaf of a saturated star).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.star_move_leaf`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.star_move_leaf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a star of order k + 2, with k at least two, remove the edge from the center to one leaf and join that leaf to a second leaf. The result is a tree with the edge degree bound and fewer leaves.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.AdjacentDegreeBound`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.attach_forces_tight`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.mul_card_neighbors_le_of_no_extension`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.star_move_leaf`
