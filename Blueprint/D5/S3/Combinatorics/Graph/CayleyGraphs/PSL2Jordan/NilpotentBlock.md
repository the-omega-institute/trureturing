# The nilpotent block

## Abstract

The nilpotent block

**Theorem 1.1 (The four normalized coefficients).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_translation_pairings`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_translation_pairings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pairings in equality and signed order have entries nq, nqχ(2), −nqχ(2), and −nq, where n = q+1.

**Theorem 1.2 (Action on the two copies).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_sourceRow_two_copy_block`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_sourceRow_two_copy_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q congruent to 3 modulo 4 the block has rows (d,dχ(2)) and (−dχ(2),−d), with d = |C|/(q−1). The cardinality is that of the actual connection set, including in characteristic three.

**Theorem 1.3 (The explicit zero-chain construction).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_sourceRow_jordan_tops`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_sourceRow_jordan_tops` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the first contracted copy as the family of tops. The two-copy block annihilates their images after one more application, and its first coordinate is injective on the tops.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_sourceRow_jordan_tops`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_sourceRow_two_copy_block`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.projective_translation_pairings`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels](ConnectionKernels.md)
