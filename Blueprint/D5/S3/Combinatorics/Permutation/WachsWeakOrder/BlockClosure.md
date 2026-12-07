# Block inversions in Wachs upper bounds

## Abstract

Block inversions in Wachs upper bounds

**Theorem 1.1 (Cotransitivity of block edges).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure.blockEdge_coTransitive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure.blockEdge_coTransitive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

A cross-block inversion or an edge from the singleton induces an edge on one side of every intermediate block.

**Theorem 1.2 (Forced inversions along block paths).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure.blockClosure_forced`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure.blockClosure_forced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

In any Wachs upper bound satisfying the record constraints, every path forces every inversion between positions of its endpoint blocks.

**Theorem 1.3 (Block ranking with maximal singleton).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure.exists_rank_blockClosure`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure.exists_rank_blockClosure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

The transitive closure determines the block ranking. Edges leave the singleton towards every later block, and no path enters it from an earlier block.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure.blockClosure_forced`
- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure.blockEdge_coTransitive`
- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure.exists_rank_blockClosure`
- Dependency: [D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockIndex](BlockIndex.md)
- Dependency: [D5/S3/Combinatorics/Permutation/WachsWeakOrder/InversionClosure](InversionClosure.md)
