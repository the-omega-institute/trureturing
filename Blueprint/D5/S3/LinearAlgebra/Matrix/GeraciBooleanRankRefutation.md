# Geraci–Kunin–Seceleanu Conjecture 7.3

## Abstract

A three-by-four binary matrix and its reduction both have Boolean rank three, with one non-simple redundancy in the original matrix.

**Definition 1.1 (The conjectured rank increment).**

$$\forall m \in Nat,\; \forall n \in Nat,\; \forall p \in Nat,\; \forall C \in \operatorname{BinaryMatrix}\left(m, n\right),\; \forall f \in \operatorname{Embedding}\left(\operatorname{Fin}\left(p\right), \operatorname{Fin}\left(n\right)\right),\; \operatorname{IsReduction}\left(C, f\right) \Rightarrow \operatorname{booleanRank}\left(C\right) = \operatorname{booleanRank}\left(\operatorname{project}\left(C, f\right)\right) + \operatorname{card}\left(\operatorname{nonSimpleIndices}\left(C\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/GeraciBooleanRankRefutation.conjecture73` (`✓ std3`).

*Citation.* Juliann Geraci, Alexander B. Kunin and Alexandra Seceleanu (2026). *Adjoints of Morphisms of Neural Codes*. DOI: [10.48550/arXiv.2603.10837](https://doi.org/10.48550/arXiv.2603.10837). URL: <https://arxiv.org/abs/2603.10837v1>.

*Commentary.*

The natural numbers m, n and p are finite dimensions. Boolean rank is the least inner dimension of a binary factorization with an OR of ANDs at each entry. The empty OR is false.

A column is redundant when its support is the intersection of a set of other indexed column supports. The empty intersection is the full row set. A redundant column is simple if a witness has size at most one. The count in the equality is taken over the non-simple redundant indices of the original matrix.

A reduction first deletes all zero columns, then deletes one currently redundant column at a time and stops when no zero or redundant column remains. The embedding f enumerates the surviving original indices, and project selects those columns in that order.

**Theorem 1.2 (A non-simple redundancy with zero rank increment).**

$$\neg conjecture73$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/GeraciBooleanRankRefutation.refutation` (`✓ std3`). ∎

*Resolves.* `Problems/geraci-kunin-seceleanu-2026-boolean-rank-c73` (refuted) by `D5/S3/LinearAlgebra/Matrix/GeraciBooleanRankRefutation.refutation`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"geraci-kunin-seceleanu-2026-boolean-rank-c73","declaration_gid":"D5/S3/LinearAlgebra/Matrix/GeraciBooleanRankRefutation.refutation","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Juliann Geraci, Alexander B. Kunin and Alexandra Seceleanu (2026). *Adjoints of Morphisms of Neural Codes*. DOI: [10.48550/arXiv.2603.10837](https://doi.org/10.48550/arXiv.2603.10837). URL: <https://arxiv.org/abs/2603.10837v1>.

*Commentary.*

This refutation concerns the displayed Conjecture 7.3 in arXiv:2603.10837v1. The witness has rows (1,1,0,1), (1,0,1,0) and (0,1,1,0). The fourth column is the intersection of the first two supports and has no empty or singleton witness. It is the only redundant column. Deleting it gives the reduced matrix with rows (1,1,0), (1,0,1) and (0,1,1).

The reduced column supports form a three-element antichain. With two generating supports A and B, the available unions are the empty set, A, B and their union, so at most two can be pairwise incomparable. Restricting any factorization of the original matrix gives one of the reduced matrix. Zero padding includes widths below two, and identity factorizations give both upper bounds. The ranks are both three, so the equality would give 3 = 3 + 1.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/GeraciBooleanRankRefutation.conjecture73`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/GeraciBooleanRankRefutation.refutation`
