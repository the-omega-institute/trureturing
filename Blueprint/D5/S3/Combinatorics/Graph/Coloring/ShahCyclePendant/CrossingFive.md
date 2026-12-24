# Alternating paths on five vertices

## Abstract

An edge bound for crossings without an alternating path on five vertices.

**Definition 1.1 (The crossing configuration).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingFive.CrossingFive`

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingFive.CrossingFive` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vertices occur in the order B, A, B, A, B, with an edge at each step. Vertices on the same side are distinct. For disjoint sides all five vertices are distinct.

**Theorem 1.2 (Edge bound when the configuration is absent).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingFive.crossingEdges_add_two_le_of_no_crossingFive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingFive.crossingEdges_add_two_le_of_no_crossingFive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose A has at least one vertex and B has at least two. With the crossing configuration absent, the number of adjacent pairs in A × B plus two is at most twice the size of A plus the size of B. The proof deletes a vertex of crossing degree at most two from A or at most one from B. If neither vertex exists, greedy choices give the configuration.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingFive.CrossingFive`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingFive.crossingEdges_add_two_le_of_no_crossingFive`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant](../ShahCyclePendant.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingPath](CrossingPath.md)
