# Nikiforov’s rank-six question

## Abstract

Nikiforov’s class of symmetric sign matrices with six equal nonzero singular values is empty.

**Definition 1.1 (The existence claim).**

$$\operatorname{claim} = (\exists (n: \mathbb{N}), (\exists (A: \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), \mathbb{R}\right)), ((\operatorname{IsSymm}\left(A\right)) \land ((\operatorname{IsSignMatrix}\left(A\right)) \land ((\operatorname{rank}\left(A\right) = 6) \land (\exists (s: \mathbb{R}), ((0 < s) \land (\forall (i: \operatorname{Fin}\left(n\right)), ((\operatorname{gramSingularValue}\left(A, i\right) = 0) \lor (\operatorname{gramSingularValue}\left(A, i\right) = s))))))))))$$

*Formalization.* `D5/S3/Quantum/Schatten/NikiforovS6/SpectralReduction.claim` (`✓ std3`).

*Citation.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Commentary.*

Question 2.20 in Extrema of graph eigenvalues, arXiv:1502.00359v1, and Question 3.12 in Beyond graph energy, arXiv:1510.02850v2, both ask whether S₆ is empty. The singular values are the square roots of the eigenvalues of the real Gram matrix AᵀA, listed with multiplicity. Rank six gives exactly six nonzero values.

**Theorem 1.2 (Nonexistence at every order).**

$$\neg (\exists (n: \mathbb{N}), (\exists (A: \operatorname{Matrix}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(n\right), \mathbb{R}\right)), ((\operatorname{IsSymm}\left(A\right)) \land ((\operatorname{IsSignMatrix}\left(A\right)) \land ((\operatorname{rank}\left(A\right) = 6) \land (\exists (s: \mathbb{R}), ((0 < s) \land (\forall (i: \operatorname{Fin}\left(n\right)), ((\operatorname{gramSingularValue}\left(A, i\right) = 0) \lor (\operatorname{gramSingularValue}\left(A, i\right) = s))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/NikiforovS6/Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/nikiforov-2015-rank-six-sign-matrices` (refuted) by `D5/S3/Quantum/Schatten/NikiforovS6/Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"nikiforov-2015-rank-six-sign-matrices","declaration_gid":"D5/S3/Quantum/Schatten/NikiforovS6/Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Vladimir Nikiforov (2015). *Extrema of graph eigenvalues*. URL: <https://arxiv.org/abs/1502.00359v1>.

*Acknowledgement.* Vladimir Nikiforov (2016). *Beyond graph energy: norms of graphs and matrices*. DOI: [10.1016/j.laa.2016.05.011](https://doi.org/10.1016/j.laa.2016.05.011). URL: <https://arxiv.org/abs/1510.02850v2>.

*Commentary.*

For order n the squared Frobenius norm is n², so the common nonzero singular value is n/√6. The integer trace and the irrationality of √6 give three eigenvalues of each sign. A simultaneous row and column sign change normalizes a positive diagonal row to ones.

The six independent core columns give a nonsingular principal block B and realize the whole matrix as U B⁻¹ Uᵀ. Its row types are determined by five signs. The spectral projection bounds each type frequency by 1/6 and trace zero gives mass 1/2 in each diagonal-sign class.

The weighted Gram matrix C satisfies C + (408/1000)B ≥ 0 and C − (408/1000)B ≥ 0 in the positive semidefinite order. Integer quadratic tests combine these inequalities against the sum of the three largest coefficients in each sign class. The core orbit calculation covers all 32,768 normalized cores. The 169 eligible representatives yield 2,827 maximal compatible extensions, with 10 deficient sign classes and 2,817 strict rational separations.

## References

- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/Refutation.result`
- Truth anchor: `D5/S3/Quantum/Schatten/NikiforovS6/SpectralReduction.claim`
- Dependency: [D5/S3/Quantum/Schatten/NikiforovS6/AllWitnesses](AllWitnesses.md)
- Dependency: [D5/S3/Quantum/Schatten/NikiforovS6/Assemble](Assemble.md)
