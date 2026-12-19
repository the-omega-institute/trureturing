# He’s Question 6.2

## Abstract

Finite-order classes and finite embeddings in the exponential multiple Riordan group over the complex numbers.

**Definition 1.1 (Generalized Riordan compression).**

Lean statement: `D5/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo.compression`

*Formalization.* `D5/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo.compression` (`✓ std3`).

*Citation.* Tian-Xiao He (2026). *Exponential Double and Multiple Riordan Arrays as Fiber Products*. DOI: [10.48550/arXiv.2611.17748](https://doi.org/10.48550/arXiv.2611.17748). URL: <https://arxiv.org/abs/2611.17748v1>.

*Commentary.*

For residue r, keep rows and columns indexed by ℓn+r. The block uses the weight (ℓn+r)! and carries its own multiplier and the common substitution. The block product agrees with the ordinary finite matrix product.

**Theorem 1.2 (Conjugacy, compression and finite embeddings).**

Lean statement: `D5/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo.question6_2`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo.question6_2` (`✓ std3`). ∎

*Resolves.* `Problems/he-2026-exponential-multiple-riordan-question-6-2` (proved) by `D5/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo.question6_2`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"he-2026-exponential-multiple-riordan-question-6-2","declaration_gid":"D5/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo.question6_2","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tian-Xiao He (2026). *Exponential Double and Multiple Riordan Arrays as Fiber Products*. DOI: [10.48550/arXiv.2611.17748](https://doi.org/10.48550/arXiv.2611.17748). URL: <https://arxiv.org/abs/2611.17748v1>.

*Acknowledgement.* Tian-Xiao He (2026). *Exponential Multiple Riordan Arrays*. DOI: [10.48550/arXiv.2611.15801](https://doi.org/10.48550/arXiv.2611.15801). URL: <https://arxiv.org/abs/2611.15801v1>.

*Commentary.*

He poses the question for ℓ ≥ 2 over the complex numbers. The Lean theorem holds for every positive ℓ, including ℓ = 1. The group consists of the actual exponential matrices given by the cyclic generating columns of equation (22).

For every finite subgroup, a single group element with trivial parameter tuple conjugates all its matrices to diagonal form. If D has common substitution slope ω and multiplier constant cᵣ in residue r, its diagonal representative has entry cᵣωⁿ at index ℓn+r and zero off the diagonal.

Each finite-order conjugacy class has exactly one diagonal parameter tuple. Its entries are complex roots of unity, and the order of the matrix is the least common multiple of their orders. A diagonal tuple has finite order exactly when every entry does. The tuple keeps the multiplier constant for every residue, with repetitions.

A family of finite-order classes of the generalized Riordan compression groups lifts to a finite-order class of the multiple group exactly when all the block slopes agree. Each block supplies its own multiplier constant. The statement concerns conjugacy classes. Interleaving the given matrices themselves requires agreement of their full substitutions in the fiber product.

A finite group embeds exactly when it is abelian and its generator rank is at most ℓ+1. The averaging construction gives a faithful complex-unit parameter representation of an embedded finite group. The finite-group rank criterion supplies the converse.

## References

- Truth anchor: `D5/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo.compression`
- Truth anchor: `D5/S3/Combinatorics/Riordan/Exponential/HeQuestionSixTwo.question6_2`
- Dependency: [D5/S3/Combinatorics/Riordan/Exponential/ExponentialArrays](ExponentialArrays.md)
- Dependency: [D5/S3/Combinatorics/Riordan/Exponential/FiniteGroupEmbedding](FiniteGroupEmbedding.md)
