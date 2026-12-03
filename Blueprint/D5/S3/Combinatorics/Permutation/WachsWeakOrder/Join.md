# Joins in the induced Wachs order

## Abstract

Joins in the induced Wachs order

**Theorem 1.1 (Constructing the least Wachs upper bound).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/Join.exists_leftWeak_join_at_record`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/Join.exists_leftWeak_join_at_record` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

Expand the block ranking to a permutation in which the singleton is at the last common odd record. Reverse a two-position block exactly when either input inverts its two positions. The inversions of this permutation contain both inputs and are forced in every Wachs common upper bound.

**Theorem 1.2 (Every pair has a join).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/Join.exists_leftWeak_join`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/Join.exists_leftWeak_join` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

Take the last common odd record of the inputs and use the construction at that record.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/Join.exists_leftWeak_join`
- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/Join.exists_leftWeak_join_at_record`
- Dependency: [D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure](BlockClosure.md)
