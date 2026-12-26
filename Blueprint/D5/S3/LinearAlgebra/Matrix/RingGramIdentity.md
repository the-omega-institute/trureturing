# Lagrange's identity over a commutative ring

## Abstract

Lagrange's identity over a commutative ring, with and without conjugation, and a rational Cauchy-Schwarz inequality.

The vectors u and v have the same finite number of entries, which may be zero, and are given as one sequence of pairs. The entries of the first theorem lie in an arbitrary commutative ring: a type with operations, together with a congruence relation that plays the part of equality and up to which the ring laws hold. For the integers this relation is equality, and for exact finite ratios it is equality of value. Sums over i < j run over all pairs of positions with the first before the second.

In the other two theorems an entry is a pair a + bi over the ring, with i squared equal to −1. Its conjugate is conj(a + bi) = a − bi and its norm is N(a + bi) = a² + b². The ring of scalars need not be ordered and need not be a field, and −1 may be a square in it.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Lagrange's identity).**

$${(\forall u, v, {(\sum_{i} \left(u_{i}\right)^{2})} \cdot {(\sum_{i} \left(v_{i}\right)^{2})} - {(\sum_{i} u_{i} \cdot v_{i})}^{2} = \sum_{i < j} {(u_{i} \cdot v_{j} - u_{j} \cdot v_{i})}^{2})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RingGramIdentity.ring_lagrange_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity holds for every commutative ring (operations and a congruence satisfying the library laws). The left side is the determinant of the two by two matrix of dot products of u and v. Each pair of positions is counted once, so no division by two occurs.

This is Omega.LagrangeSchur.lagrange_gram.

**Theorem 1.2 (Lagrange's identity with conjugation).**

$${(\forall u, v, {(\sum_{i} \operatorname{N}\left(u_{i}\right))} \cdot {(\sum_{i} \operatorname{N}\left(v_{i}\right))} - \operatorname{N}\left(\sum_{i} \operatorname{conj}\left(u_{i}\right) \cdot v_{i}\right) = \sum_{i < j} \operatorname{N}\left(u_{i} \cdot v_{j} - u_{j} \cdot v_{i}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RingGramIdentity.ring_hermitian_lagrange_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity holds for every commutative ring of scalars (operations and a congruence satisfying the library laws), and the equation is between scalars.

This is Omega.LagrangeSchur.ComplexGram.lagrange_gram_norm.

**Theorem 1.3 (The Cauchy–Schwarz inequality for complex rational vectors).**

$${(\forall u, v, \operatorname{N}\left(\sum_{i} \operatorname{conj}\left(u_{i}\right) \cdot v_{i}\right) \le {(\sum_{i} \operatorname{N}\left(u_{i}\right))} \cdot {(\sum_{i} \operatorname{N}\left(v_{i}\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RingGramIdentity.rational_hermitian_cauchy_schwarz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here the scalars are exact finite ratios, ordered by value.

This is Omega.LagrangeSchur.ComplexGram.rational_cauchy_schwarz_norm.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RingGramIdentity.rational_hermitian_cauchy_schwarz`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RingGramIdentity.ring_hermitian_lagrange_gram`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RingGramIdentity.ring_lagrange_gram`
