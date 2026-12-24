# Graphs from six-point transversal blocks

## Abstract

Graphs from six-point transversal blocks.

**Theorem 1.1 (Tight apex pairs force the full join).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/BlockGraph.exists_block_graph`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/BlockGraph.exists_block_graph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Take a nonempty finite set of copies of the residues modulo 67. Suppose six-point blocks cover all old points, meet each copy at most once, and intersect in at most two points for distinct labels. There is a simple graph on the old points and block labels whose eight-adjacency dimension is at most the old point count. Its one-vertex join is feasible and has dimension equal to its order. Inside each copy the seven closed nonneighbors are a translate of zero and the signed residues one, four, and sixteen. Distinct such translates meet in at most two points. A block vertex has precisely its six block points as old nonneighbors. The pair formed by the apex and a block vertex forces the apex, that vertex, and the six points into every join generator.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/EightAdjacency/BlockGraph.exists_block_graph`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/EightAdjacency/UpperBound](UpperBound.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BlockGraph](../SixAdjacency/BlockGraph.md)
