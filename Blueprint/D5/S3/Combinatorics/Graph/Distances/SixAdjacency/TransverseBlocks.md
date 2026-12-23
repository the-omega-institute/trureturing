# Removing blocks that repeat a copy

## Abstract

Removing blocks that repeat a copy.

**Theorem 1.1 (Loss from repeated copies).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/TransverseBlocks.discarded_blocks_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/TransverseBlocks.discarded_blocks_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a packing whose blocks meet pairwise in at most one point, at most 36 blocks per copy fail to meet all copies at most once. Charge each discarded block to a pair of its points within a single copy. The packing condition makes these charges distinct, and a nine-point copy contains 36 pairs.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/SixAdjacency/TransverseBlocks.discarded_blocks_bound`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/SixAdjacency/JoinGenerator](JoinGenerator.md)
