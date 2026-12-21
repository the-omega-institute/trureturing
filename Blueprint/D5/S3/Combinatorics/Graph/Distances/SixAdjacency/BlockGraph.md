# Graphs from four-point blocks

## Abstract

Graphs from four-point blocks.

**Definition 1.1 (The block graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BlockGraph.base`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BlockGraph.base` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each copy consists of the nine points of a three-by-three grid. Two points of one copy are adjacent when both coordinates differ. Join different copies completely. Add a clique vertex for each selected block and make its old nonneighbors precisely the points of that block.

**Theorem 1.2 (Apex and block vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BlockGraph.apex_block_forces_all`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BlockGraph.apex_block_forces_all` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a block of size four, every six-adjacency generator of the join contains the new apex, the vertex of that block and all four points of the block. These are the six full distinguishers of the apex and the block vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BlockGraph.apex_block_forces_all`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BlockGraph.base`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension](../JoinAdjacencyDimension.md)
