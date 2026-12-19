# Projective Orbit Determinant

## Abstract

Projective orbit determinant

**Theorem 1.1 (Determinant of the orbit translation matrix).**

$$\forall K \in FiniteField,\; \forall V \in \operatorname{FiniteDimensionalSpace}\left(K\right),\; \operatorname{det}\left(B\right) = \operatorname{C}\left((0-1)^{N}\cdot(q-1)\right)\cdot\operatorname{directCoefficientPolynomial}\left(incident, q\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FunctionalBatch/ProjectiveOrbit.projectiveOrbitMatrix_det` (`✓ std3`). ∎

*Citation.* Isaac Barouch Essayag, Aryeh Lev Zabokritskiy (2026). *The Functional Batch Conjecture And Its Extension To All Finite Fields*. URL: <https://arxiv.org/abs/2611.34382v1>.

*Commentary.*

Essayag and Zabokritskiy, Lemma 3.3. Write q for the field cardinality, P for its projective point type in V, and N for the cardinality of P. B is the orbit translation matrix. The indexed family incident consists of the projective points of each dual kernel, one subset for each dual projective point. The row and column labels are the scalar orbits of a finite-dimensional space over a finite field. The zero orbit has its own label. The coefficient of x_p in the i,j entry counts nonzero vectors on p that take the chosen row representative into orbit j by translation.

The constant column has eigenvalue (q − 1)X. A dual projective point h supplies the column q times the indicator of its kernel minus one, with eigenvalue qX_h − X. The weight of the zero orbit is one and the weight of each projective point is q − 1. The weighted Gram matrix is diagonal with nonzero entries. The columns form an invertible square change of basis over the rationals, and cancellation over the integer polynomial ring gives the determinant.

**Theorem 1.2 (Every demand occurs in the determinant expansion).**

$$\forall K \in FiniteField,\; \forall V \in \operatorname{FiniteDimensionalSpace}\left(K\right),\; \forall ell \in Nat,\; 2 \le ell \Rightarrow \left(q = 2^{ell} \Rightarrow \left(1 \le \operatorname{finrank}\left(K, V\right) \Rightarrow \left(\forall c \in \operatorname{Finsupp}\left(P, Nat\right),\; \operatorname{weight}\left(c\right) = N+1 \Rightarrow \left(\neg \operatorname{coeff}\left(\operatorname{det}\left(B\right), c\right) = 0\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FunctionalBatch/ProjectiveOrbit.projectiveOrbitMatrix_det_coeff_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Isaac Barouch Essayag, Aryeh Lev Zabokritskiy (2026). *The Functional Batch Conjecture And Its Extension To All Finite Fields*. URL: <https://arxiv.org/abs/2611.34382v1>.

*Commentary.*

For a field of order 2^ℓ with ℓ at least two and a space of positive dimension, every monomial of degree one more than the projective point count has a nonzero determinant coefficient. The polynomial lies over the integers. The projective points in each dual kernel supply the indexed subsets in the direct coefficient argument.

## References

- Truth anchor: `D5/S3/Combinatorics/FunctionalBatch/ProjectiveOrbit.projectiveOrbitMatrix_det`
- Truth anchor: `D5/S3/Combinatorics/FunctionalBatch/ProjectiveOrbit.projectiveOrbitMatrix_det_coeff_ne_zero`
- Dependency: [D5/S3/Combinatorics/FunctionalBatch/Coefficient](Coefficient.md)
