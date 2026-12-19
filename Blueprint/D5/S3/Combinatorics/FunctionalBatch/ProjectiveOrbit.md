# Projective Orbit Determinant

## Abstract

Projective orbit determinant

**Theorem 1.1 (Determinant of the orbit translation matrix).**

$$\forall K \in FiniteField,\; \forall V \in \operatorname{FiniteDimensionalSpace}\left(K\right),\; [\operatorname{Fintype}\left(\operatorname{Projectivization}\left(K, V\right)\right)] [\operatorname{Fintype}\left(\operatorname{Projectivization}\left(K, \operatorname{Dual}\left(K, V\right)\right)\right)] \operatorname{det}\left(\operatorname{projectiveOrbitMatrix}\left(K, V\right)\right) = \operatorname{C}\left((0-1)^{\operatorname{projectiveCount}\left(\operatorname{NatCard}\left(K\right), \operatorname{finrank}\left(K, V\right)\right)}\cdot(\operatorname{NatCard}\left(K\right)-1)\right)\cdot\operatorname{directCoefficientPolynomial}\left(((h:\operatorname{Projectivization}\left(K, \operatorname{Dual}\left(K, V\right)\right)) \mapsto \operatorname{projectivePointsIn}\left(\operatorname{projectiveKernel}\left(h\right)\right)), \operatorname{NatCard}\left(K\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FunctionalBatch/ProjectiveOrbit.projectiveOrbitMatrix_det` (`✓ std3`). ∎

*Citation.* Isaac Barouch Essayag, Aryeh Lev Zabokritskiy (2026). *The Functional Batch Conjecture And Its Extension To All Finite Fields*. URL: <https://arxiv.org/abs/2611.34382v1>.

*Commentary.*

Essayag and Zabokritskiy, Lemma 3.3. The determinant uses the field order as an integer and the projective point count as a natural exponent. Each dual projective point indexes the finite set of projective points of its kernel. The row and column labels are the scalar orbits of a finite-dimensional space over a finite field. The zero orbit has its own label. The coefficient of x_p in the i,j entry counts nonzero vectors on p that take the chosen row representative into orbit j by translation.

The constant column has eigenvalue (q − 1)X. A dual projective point h supplies the column q times the indicator of its kernel minus one, with eigenvalue qX_h − X. The weight of the zero orbit is one and the weight of each projective point is q − 1. The weighted Gram matrix is diagonal with nonzero entries. The columns form an invertible square change of basis over the rationals, and cancellation over the integer polynomial ring gives the determinant.

**Theorem 1.2 (Every demand occurs in the determinant expansion).**

$$\forall K \in FiniteField,\; \forall V \in \operatorname{FiniteDimensionalSpace}\left(K\right),\; [\operatorname{Fintype}\left(\operatorname{Projectivization}\left(K, V\right)\right)] [\operatorname{Fintype}\left(\operatorname{Projectivization}\left(K, \operatorname{Dual}\left(K, V\right)\right)\right)] \forall ell \in Nat,\; 2 \le ell \Rightarrow \left(\operatorname{NatCard}\left(K\right) = 2^{ell} \Rightarrow \left(1 \le \operatorname{finrank}\left(K, V\right) \Rightarrow \left(\forall c \in \operatorname{Finsupp}\left(\operatorname{Projectivization}\left(K, V\right), Nat\right),\; \operatorname{weight}\left(c\right) = \operatorname{projectiveCount}\left(\operatorname{NatCard}\left(K\right), \operatorname{finrank}\left(K, V\right)\right)+1 \Rightarrow \left(\neg \operatorname{coeff}\left(\operatorname{det}\left(\operatorname{projectiveOrbitMatrix}\left(K, V\right)\right), c\right) = 0\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FunctionalBatch/ProjectiveOrbit.projectiveOrbitMatrix_det_coeff_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Isaac Barouch Essayag, Aryeh Lev Zabokritskiy (2026). *The Functional Batch Conjecture And Its Extension To All Finite Fields*. URL: <https://arxiv.org/abs/2611.34382v1>.

*Commentary.*

For a field of order 2^ℓ with ℓ at least two and a space of positive dimension, every monomial of degree one more than the projective point count has a nonzero determinant coefficient. The polynomial lies over the integers. The projective points in each dual kernel supply the indexed subsets in the direct coefficient argument.

## References

- Truth anchor: `D5/S3/Combinatorics/FunctionalBatch/ProjectiveOrbit.projectiveOrbitMatrix_det`
- Truth anchor: `D5/S3/Combinatorics/FunctionalBatch/ProjectiveOrbit.projectiveOrbitMatrix_det_coeff_ne_zero`
- Dependency: [D5/S3/Combinatorics/FunctionalBatch/Coefficient](Coefficient.md)
