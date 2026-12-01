# The sharp Toeplitz number in dimension three

## Abstract

The sharp ordinary Toeplitz factor count in dimension three is three for all, invertible, and singular complex matrices.

**Definition 1.1 (Positive ordered Toeplitz decompositions).**

$$\forall (A: \mathbb{C}^{3\times3}), (\forall (k: \mathbb{N}), ((\operatorname{\mathit{HasToeplitzDecomposition}}\left(A, k\right)) \Leftrightarrow ((0 < k) \land (\exists (F: \operatorname{\mathit{Fin}}\left(k\right) \to \mathbb{C}^{3\times3}), ((\forall (i: \operatorname{\mathit{Fin}}\left(k\right)), (\operatorname{\mathit{IsOrdinaryToeplitz}}\left(F\left(i\right)\right))) \land (A = \operatorname{\mathit{prod}}\left(\operatorname{\mathit{ofFn}}\left(F\right)\right)))))))$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.HasToeplitzDecomposition` (`✓ std3`).

*Citation.* Ignacio García-Marco, Irene Márquez-Corbella, Daniel Seco (2025). *On the minimum number of Toeplitz factors of a matrix*. DOI: [10.48550/arXiv.2506.16432](https://doi.org/10.48550/arXiv.2506.16432). URL: <https://arxiv.org/abs/2506.16432v1>.

*Commentary.*

A decomposition of length k uses k same-size ordinary Toeplitz matrices, multiplied in index order. The length must be positive for every input, including zero and the identity.

**Theorem 1.2 (Three invertible factors).**

$$\forall (A: \mathbb{C}^{3\times3}), ((\operatorname{\mathit{IsUnit}}\left(A\right)) \Rightarrow (\exists (F: \operatorname{\mathit{Fin}}\left(3\right) \to \mathbb{C}^{3\times3}), ((\forall (i: \operatorname{\mathit{Fin}}\left(3\right)), (\operatorname{\mathit{IsOrdinaryToeplitz}}\left(F\left(i\right)\right))) \land ((\forall (i: \operatorname{\mathit{Fin}}\left(3\right)), (\operatorname{\mathit{IsUnit}}\left(F\left(i\right)\right))) \land (A = \operatorname{\mathit{prod}}\left(\operatorname{\mathit{ofFn}}\left(F\right)\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.invertible_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An invertible complex matrix of size three has rank three. The ordered rank-three factorization supplies three ordinary Toeplitz factors that are all invertible.

**Theorem 1.3 (Three factors in every rank).**

$$\forall (A: \mathbb{C}^{3\times3}), (\operatorname{\mathit{HasToeplitzDecomposition}}\left(A, 3\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.all_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ignacio García-Marco, Irene Márquez-Corbella, Daniel Seco (2025). *On the minimum number of Toeplitz factors of a matrix*. DOI: [10.48550/arXiv.2506.16432](https://doi.org/10.48550/arXiv.2506.16432). URL: <https://arxiv.org/abs/2506.16432v1>.

*Commentary.*

The rank is at most three. Rank zero uses zero followed by two identities. For rank one, write the matrix as an outer product. Two lower triangular Toeplitz matrices on either side of the upper-right matrix unit give that product, as in Proposition 4.1. ToeplitzRankTwo supplies the rank-two factors, and ToeplitzInvertibleThree supplies the ordered product in rank three.

**Definition 1.4 (Least positive factor count).**

$$\forall (A: \mathbb{C}^{3\times3}), (\operatorname{\mathit{toeplitzNumber}}\left(A\right) = \min\{k: \mathbb{N} \mid \operatorname{\mathit{HasToeplitzDecomposition}}\left(A, k\right)\})$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.toeplitzNumber` (`✓ std3`).

*Citation.* Ignacio García-Marco, Irene Márquez-Corbella, Daniel Seco (2025). *On the minimum number of Toeplitz factors of a matrix*. DOI: [10.48550/arXiv.2506.16432](https://doi.org/10.48550/arXiv.2506.16432). URL: <https://arxiv.org/abs/2506.16432v1>.

*Commentary.*

The length-three decomposition makes the set of admissible positive lengths nonempty. The Toeplitz number takes its least element.

**Theorem 1.5 (Attainment and minimality).**

$$\forall (A: \mathbb{C}^{3\times3}), ((\operatorname{\mathit{HasToeplitzDecomposition}}\left(A, \operatorname{\mathit{toeplitzNumber}}\left(A\right)\right)) \land (\forall (k: \mathbb{N}), ((\operatorname{\mathit{HasToeplitzDecomposition}}\left(A, k\right)) \Rightarrow (\operatorname{\mathit{toeplitzNumber}}\left(A\right) \le k))))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.toeplitzNumber_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There is a decomposition at the selected length, and every positive decomposition length is at least that large.

**Theorem 1.6 (Invertible witness of length three).**

$$(\operatorname{\mathit{IsUnit}}\left(\operatorname{\mathit{diag}}\left(1, 2, 3\right)\right)) \land (\operatorname{\mathit{toeplitzNumber}}\left(\operatorname{\mathit{diag}}\left(1, 2, 3\right)\right) = 3)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.invertible_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ignacio García-Marco, Irene Márquez-Corbella, Daniel Seco (2025). *On the minimum number of Toeplitz factors of a matrix*. DOI: [10.48550/arXiv.2506.16432](https://doi.org/10.48550/arXiv.2506.16432). URL: <https://arxiv.org/abs/2506.16432v1>.

*Commentary.*

The diagonal matrix with entries 1, 2, 3 is invertible. The nine entry equations for a two-factor product yielding a diagonal matrix with entries d, e, f force e(d − e)(f − d)(f − e) to vanish by the polynomial certificate in Theorem 3.2. This expression is −4 for the witness. An ordinary Toeplitz identity would extend any length-one decomposition to length two, so the least positive length is three.

**Theorem 1.7 (Singular witness of length three).**

$$(\operatorname{\mathit{rank}}\left(\operatorname{\mathit{diag}}\left(0, 1, 2\right)\right) = 2) \land ((\neg(\operatorname{\mathit{IsUnit}}\left(\operatorname{\mathit{diag}}\left(0, 1, 2\right)\right))) \land (\operatorname{\mathit{toeplitzNumber}}\left(\operatorname{\mathit{diag}}\left(0, 1, 2\right)\right) = 3))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.rank_two_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ignacio García-Marco, Irene Márquez-Corbella, Daniel Seco (2025). *On the minimum number of Toeplitz factors of a matrix*. DOI: [10.48550/arXiv.2506.16432](https://doi.org/10.48550/arXiv.2506.16432). URL: <https://arxiv.org/abs/2506.16432v1>.

*Commentary.*

The diagonal matrix with entries 0, 1, 2 has rank two and is singular. The same polynomial obstruction evaluates to −2. Identity padding again excludes length one.

**Theorem 1.8 (Three attained maxima).**

$$(\operatorname{\mathit{IsGreatest}}\left(\operatorname{\mathit{range}}\left(\operatorname{\mathit{toeplitzNumber}}\right), 3\right)) \land ((\operatorname{\mathit{IsGreatest}}\left(\operatorname{\mathit{image}}\left(\operatorname{\mathit{toeplitzNumber}}, \{A: \mathbb{C}^{3\times3} \mid \operatorname{\mathit{IsUnit}}\left(A\right)\}\right), 3\right)) \land (\operatorname{\mathit{IsGreatest}}\left(\operatorname{\mathit{image}}\left(\operatorname{\mathit{toeplitzNumber}}, \{A: \mathbb{C}^{3\times3} \mid \neg(\operatorname{\mathit{IsUnit}}\left(A\right))\}\right), 3\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.sharp_factor_count` (`✓ std3`). ∎

*Resolves.* `Problems/garcia-marco-2025-toeplitz-three` (proved) by `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.sharp_factor_count`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"garcia-marco-2025-toeplitz-three","declaration_gid":"D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.sharp_factor_count","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ignacio García-Marco, Irene Márquez-Corbella, Daniel Seco (2025). *On the minimum number of Toeplitz factors of a matrix*. DOI: [10.48550/arXiv.2506.16432](https://doi.org/10.48550/arXiv.2506.16432). URL: <https://arxiv.org/abs/2506.16432v1>.

*Commentary.*

The uniform upper bound is attained by the invertible and singular witnesses. The largest least positive length is three over all complex matrices of size three, over the invertible inputs, and over the singular inputs. The maximum over all inputs settles the dimension-three specialization of Conjecture 5.3 of García-Marco, Márquez-Corbella and Seco. Higher dimensions are outside the theorem's scope.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.HasToeplitzDecomposition`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.all_three`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.invertible_three`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.invertible_witness`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.rank_two_witness`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.sharp_factor_count`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.toeplitzNumber`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree.toeplitzNumber_spec`
- Dependency: [D5/S3/LinearAlgebra/Matrix/ToeplitzInvertibleThree](ToeplitzInvertibleThree.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/ToeplitzRankTwo](ToeplitzRankTwo.md)
