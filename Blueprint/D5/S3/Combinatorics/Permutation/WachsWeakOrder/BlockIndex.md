# Block indices around an odd singleton

## Abstract

Block indices around an odd singleton

**Theorem 1.1 (The block index is monotone).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockIndex.blockOf_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockIndex.blockOf_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

Reading positions in order gives a nondecreasing sequence of block indices.

**Theorem 1.2 (Each block head has its prescribed index).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockIndex.blockOf_blockHead`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockIndex.blockOf_blockHead` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

The head of each block accounts for the missing position in the singleton block. It selects a representative of that block.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockIndex.blockOf_blockHead`
- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockIndex.blockOf_mono`
- Dependency: [D5/S3/Combinatorics/Permutation/WachsWeakOrder/OddRecord](OddRecord.md)
