# Six-adjacency generation by the old vertices

## Abstract

Six-adjacency generation by the old vertices.

**Theorem 1.1 (The old points generate the base graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BaseGenerator.old_vertices_generator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BaseGenerator.old_vertices_generator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose each block has four points, meets each copy at most once and shares at most one point with any other block. The old points form a six-adjacency generator. Pairs within one copy already have six local distinguishers. The old nonneighbors of a grid point form its row and column, counted with their common point only once. For other pairs, the symmetric difference of their old nonneighbor sets gives at least six distinguishers.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BaseGenerator.old_vertices_generator`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BlockGraph](BlockGraph.md)
