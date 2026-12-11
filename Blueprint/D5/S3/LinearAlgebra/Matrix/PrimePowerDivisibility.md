# Prime-power divisibility of an integral spectrum

## Abstract

A single matrix power detects prime-power divisibility throughout the integral spectrum.

**Theorem 1.1 (Divisibility of eigenvalues and matrix-power entries).**

$$\forall I \in Type,\; [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] [\operatorname{Nonempty}\left(I\right)] \forall A \in \operatorname{Matrix}\left(I, I, \mathbb{Z}\right),\; \forall p \in \mathbb{N},\; \forall r \in \mathbb{N},\; [\operatorname{Fact}\left(\operatorname{Prime}\left(p\right)\right)] 1 \le r \Rightarrow (\forall a \in \mathbb{C},\; a \in \operatorname{spectrum}\left(\mathbb{C}, \operatorname{complexMatrix}\left(A\right)\right) \Rightarrow (\exists z \in \mathbb{Z},\; a = \operatorname{complexCast}\left(z\right))) \Rightarrow ((\forall a \in \mathbb{C},\; a \in \operatorname{spectrum}\left(\mathbb{C}, \operatorname{complexMatrix}\left(A\right)\right) \Rightarrow (\exists z \in \mathbb{Z},\; \operatorname{intCast}\left(p\right)^{r} \mid z \land a = \operatorname{complexCast}\left(z\right))) \Leftrightarrow (\forall x \in I,\; \forall y \in I,\; \operatorname{intCast}\left(p\right)^{r \times ((r \times (\operatorname{FintypeCard}\left(I\right) - 1) + 1) - \operatorname{FintypeCard}\left(I\right) + 1)} \mid (A^{r \times (\operatorname{FintypeCard}\left(I\right) - 1) + 1})\left(x, y\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/PrimePowerDivisibility.matrix_prime_power_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be an integer matrix indexed by a nonempty finite type. The matrix complexMatrix(A) is obtained by casting each entry to the complex numbers. Assume that each eigenvalue of this complex matrix is the cast of an integer. For dimension n, prime p and positive exponent r, put m = r(n − 1) + 1 and k = r(m − n + 1). The theorem compares divisibility by the integer prime powers p to the r and p to the k.

For the forward implication set d equal to p to the r and divide the matrix by d. Each complex root of the scaled characteristic polynomial is an integer, so the polynomial lifts to a monic integer polynomial of degree n. Reduce the monomial of degree m modulo this polynomial. Cayley–Hamilton then expresses the scaled matrix power as an integer linear combination of the scaled powers of degree below n. Multiplying by d to the n − 1 clears all denominators. This gives the stated divisibility of every entry.

For the reverse implication divide the matrix power by p to the k. The result is an integer matrix. For each original integer eigenvalue z, its m-th power divided by p to the k is an eigenvalue of the quotient. It is both rational and an algebraic integer, so it is an integer. For nonzero z, this bounds the valuation of its m-th power below by k. The inequality k > (r − 1)m forces the valuation of z to be at least r. The eigenvalue zero is divisible by every prime power.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PrimePowerDivisibility.matrix_prime_power_iff`
- Dependency: [D5/S3/LinearAlgebra/Matrix/SpectralIntegrality](SpectralIntegrality.md)
