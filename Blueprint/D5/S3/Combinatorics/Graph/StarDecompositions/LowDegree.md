# Low-degree vertices

## Abstract

Low-degree vertices.

**Theorem 1.1 (Decomposition around a low-degree vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/LowDegree.starDecomposition_of_lowDegree_cyclic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/LowDegree.starDecomposition_of_lowDegree_cyclic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k at least nine, an adjacent degree-sum of at least k squared suffices for a complete multipartite graph with a vertex with degree between k+1 and 2k-1 inclusive. Orient the induced graph outside the pivot part subject to its edge-density bound. Use cyclic allocation on edges across the part to complete the scores.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/LowDegree.starDecomposition_of_lowDegree_cyclic`
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/Orientations](Orientations.md)
