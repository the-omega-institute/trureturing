# Ranking the transitive closure of block inversions

## Abstract

Ranking the transitive closure of block inversions

**Theorem 1.1 (Cotransitivity survives transitive closure).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/InversionClosure.closure_coTransitive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/InversionClosure.closure_coTransitive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

Split a path at an intermediate index. If its final edge crosses the index, cotransitivity supplies an edge on one of the two sides.

**Theorem 1.2 (Realization by a permutation).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/InversionClosure.exists_blockRanking`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/InversionClosure.exists_blockRanking` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

A transitive and cotransitive relation on ordered pairs gives a strict total comparison. Ranking this comparison gives a bijection of the finite index set.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/InversionClosure.closure_coTransitive`
- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/InversionClosure.exists_blockRanking`
