# The ternary reflection recurrence over a commutative ring

## Abstract

Over any commutative ring, the ternary reflection recurrence of quaternions from two terms of norm one is equivalent to unit norms with the Chebyshev closed form and Chebyshev inner products.

A commutative ring is given here by operations and a congruence relation that plays the part of equality and up to which the ring laws hold. For the integers this relation is equality, and for exact finite ratios it is equality of value. The ring need not be ordered, and two need not be invertible in it.

The quaternions have four coordinates in the ring, |x|² is the sum of the squares of the coordinates and a·b is the dot product. The polynomials T(n) and U(n) are the Chebyshev polynomials of the first and of the second kind, with U(−1) = 0.

The mathematics belongs to OmegaMath, and the theorem below applies its proof.

**Theorem 1.1 (The recurrence is equivalent to the closed form).**

$$\forall x \in QuaternionSequences,\; \left(\left(\left|x_{0}\right|^{2} = 1 \land \left|x_{1}\right|^{2} = 1\right) \land \left(\forall n \in \mathbb{N},\; x_{n + 2} = x_{n + 1} \cdot {\overline{x_{n}}} \cdot x_{n + 1}\right)\right) \Leftrightarrow \left(\forall n \in \mathbb{N},\; \left(\left|x_{n}\right|^{2} = 1 \land x_{n + 1} = \left(U_{n}\right)\left({(\operatorname{dot}\left(x_{0}, x_{1}\right))}\right) \cdot x_{1} - \left(U_{n - 1}\right)\left({(\operatorname{dot}\left(x_{0}, x_{1}\right))}\right) \cdot x_{0}\right) \land \operatorname{dot}\left(x_{0}, x_{n}\right) = \left(T_{n}\right)\left({(\operatorname{dot}\left(x_{0}, x_{1}\right))}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Comparison/RingReflectionChebyshev.reflection_iff_chebyshev` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both sides speak about the same sequence, and the argument of the polynomials is the dot product of its first two terms.

This is Omega.Chebyshev.reflection_iff_chebyshev.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/Comparison/RingReflectionChebyshev.reflection_iff_chebyshev`
