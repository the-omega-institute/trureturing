# Bhunia–Damase–Khare Question 7.4

## Abstract

Equality in Schur powers of the numerical radius.

**Definition 1.1 (Entrywise power).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.schurPower`

*Formalization.* `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.schurPower` (`✓ std3`).

*Citation.* Pintu Bhunia, Sujit Sakharam Damase, Apoorva Khare (2025). *Numerical radius and ℓₚ operator norm of Kronecker products and Schur powers: inequalities and equalities*. DOI: [10.48550/arXiv.2501.03638](https://doi.org/10.48550/arXiv.2501.03638). URL: <https://arxiv.org/abs/2501.03638v2>.

*Commentary.*

For any square complex matrix A and any natural exponent m, the entry at (i,j) is A(i,j) raised to m.

**Definition 1.2 (Euclidean numerical radius).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.numericalRadius`

*Formalization.* `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.numericalRadius` (`✓ std3`).

*Citation.* Pintu Bhunia, Sujit Sakharam Damase, Apoorva Khare (2025). *Numerical radius and ℓₚ operator norm of Kronecker products and Schur powers: inequalities and equalities*. DOI: [10.48550/arXiv.2501.03638](https://doi.org/10.48550/arXiv.2501.03638). URL: <https://arxiv.org/abs/2501.03638v2>.

*Commentary.*

For a square complex matrix A on a finite index type, take the real supremum of the norms of the complex inner products of x with A applied to x. The vector x ranges over the sphere of radius one around zero in the Euclidean space. On every nonempty index type compactness gives a maximum.

**Definition 1.3 (Weighted permutation block at scale s).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.HasWeightedBlock`

*Formalization.* `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.HasWeightedBlock` (`✓ std3`).

*Citation.* Pintu Bhunia, Sujit Sakharam Damase, Apoorva Khare (2025). *Numerical radius and ℓₚ operator norm of Kronecker products and Schur powers: inequalities and equalities*. DOI: [10.48550/arXiv.2501.03638](https://doi.org/10.48550/arXiv.2501.03638). URL: <https://arxiv.org/abs/2501.03638v2>.

*Commentary.*

For an n by n complex matrix A and a real scale s, there exist k with 0 < k ≤ n, an equivalence q from Fin k ⊕ Fin (n−k) to Fin n, a permutation σ of Fin k, weights d on Fin k of modulus one, and a complex (n−k) by (n−k) matrix B of Euclidean operator norm at most one. The matrix with entries A(q(i),q(j)) is s times the block matrix with diagonal blocks diag(d) times the permutation matrix of σ, and B, and zero off-diagonal blocks.

The row i of the permutation matrix has its one in column σ(i). Its action sends the jth basis vector to the basis vector at σ⁻¹(j). The change of coordinates sends the new jth basis vector to the old basis vector at q(j), giving the similarity Q* A Q. If k = n, the complementary matrix is empty and has operator norm zero.

**Theorem 1.4 (Three equivalent conditions).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.result`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.result` (`✓ std3`). ∎

*Resolves.* `Problems/bhunia-damase-khare-2025-schur-radius-question-74` (proved) by `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bhunia-damase-khare-2025-schur-radius-question-74","declaration_gid":"D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pintu Bhunia, Sujit Sakharam Damase, Apoorva Khare (2025). *Numerical radius and ℓₚ operator norm of Kronecker products and Schur powers: inequalities and equalities*. DOI: [10.48550/arXiv.2501.03638](https://doi.org/10.48550/arXiv.2501.03638). URL: <https://arxiv.org/abs/2501.03638v2>.

*Commentary.*

For every n ≥ 2, every n by n complex A and every fixed natural m₀ ≥ 3, the following three conditions are equivalent. First, the numerical radius of A equals its Euclidean operator norm and the radius of every positive entrywise power is the corresponding power of the radius of A. Second, the radius of the entrywise m₀th power equals the m₀th power of the Euclidean operator norm of A. Third, A is zero or has the stated weighted block at scale equal to its Euclidean operator norm.

At an attaining vector the finite real gap splits into row and column deficits, the drop from squared to m₀th powers of entry moduli, and weighted squared differences of coordinate moduli. Their simultaneous vanishing selects a permutation of the support and exhausts the squared row and column budgets there. Zero padding proves the complement bound. Theorem 7.5 already gives sufficiency under permutation similarity and scaling and establishes necessity in rank one.

**Theorem 1.5 (Sharpness of the exponent threshold).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.exponent_two_sharp`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.exponent_two_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pintu Bhunia, Sujit Sakharam Damase, Apoorva Khare (2025). *Numerical radius and ℓₚ operator norm of Kronecker products and Schur powers: inequalities and equalities*. DOI: [10.48550/arXiv.2501.03638](https://doi.org/10.48550/arXiv.2501.03638). URL: <https://arxiv.org/abs/2501.03638v2>.

*Commentary.*

The two by two complex matrix H with rows (3/5, 4/5) and (4/5, −3/5) has Euclidean operator norm one and numerical radius one. The radius of its Schur square is one and that of its Schur cube is strictly below one.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.HasWeightedBlock`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.exponent_two_sharp`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.numericalRadius`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.result`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BhuniaSchurRadius.schurPower`
