# Packing the old points of the graph

## Abstract

Packing the old points of the graph.

**Theorem 1.1 (Number of surviving blocks).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/GraphPacking.keptOldPacking_finite_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/GraphPacking.keptOldPacking_finite_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With c copies, put n = 9c and let B count the blocks retained at depth d. Then binom(n,2) ≤ 6B + 216c + 7dn + n²/(2·4ᵈ). Discarding each block that repeats a copy costs six pairs, and at most 36c blocks are discarded.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/GraphPacking.keptOldPacking_finite_bound`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/RecursivePacking](RecursivePacking.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/TransverseBlocks](TransverseBlocks.md)
