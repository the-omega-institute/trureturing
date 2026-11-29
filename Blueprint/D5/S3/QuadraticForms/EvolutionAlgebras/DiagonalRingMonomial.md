# Monomial decomposition over a commutative ring

## Abstract

Invertible matrices preserving perfect diagonal products decompose over orthogonal idempotents.

Let b be a finite basis of a module over a commutative ring. Assume mixed products vanish and the constant products of b form a second basis. The arity m is at least two. Write A for a matrix acting on column vectors and B for its inverse.

**Theorem 1.1 (The inverse matrix determines the permutation partition).**

$$\left(\operatorname{Preserves}\left(A\right) \land A \cdot B = 1\right) \Rightarrow \operatorname{PermutationDecomposition}\left(A, B\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/DiagonalRingMonomial.product_preserving_monomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In row i, let a and c be entries from distinct columns. Put both labels into a mixed tuple, and fill its other m−2 slots with any single column label. This yields that column’s (m−2)nd power times ac equal to zero. The entries of a unimodular row generate the unit ideal, so ac = 0. Products of the row idempotents AᵢⱼBⱼᵢ give a complete orthogonal partition indexed by bijective row-to-column assignments. On a permutation piece, the only possible entry in each row is a unit in that corner ring.

**Theorem 1.2 (Product preservation on each corner).**

$$w_{j} \cdot c\left(i, j\right) = {w_{i}}^{m} \cdot c\left(p\left(i\right), p\left(j\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/DiagonalRingMonomial.projected_structure_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here p is the input-to-output permutation on a corner, wᵢ is its unit for input i, and c(i,j) is the j-coordinate of the constant product at input i. Project the constant-tuple identities to the corner ring and compare the coordinates in the underlying natural basis.

**Theorem 1.3 (The corner projection in coordinates).**

$$\operatorname{val}\left(\operatorname{proj}\left(e, i, x\right)\right) = e_{i} \cdot x$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/DiagonalRingMonomial.cornerProjection_val` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The projection into the corner of an idempotent acts by multiplication by that idempotent.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/DiagonalRingMonomial.cornerProjection_val`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/DiagonalRingMonomial.product_preserving_monomial`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/DiagonalRingMonomial.projected_structure_coefficients`
