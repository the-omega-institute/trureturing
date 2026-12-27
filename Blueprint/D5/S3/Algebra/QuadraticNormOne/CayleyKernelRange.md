# Kernel and range of the Cayley map for every discriminant

## Abstract

The kernel and the range of the quotient of an element by its conjugate in a quadratic algebra over any field with decidable zero, for every discriminant and every characteristic.

The elements of the algebra are z = x + yt with t² = bt + c. The conjugate conj(z) is x + by − yt, the norm N(z) is x² + bxy − cy² and the discriminant is b² + 4c. The discriminant may be zero and the characteristic is arbitrary.

The coefficients lie in a field, which is given by its operations and a relation that plays the part of equality. Nothing is said about the inverse of zero. Every element of the field is assumed to be zero or not zero.

The Cayley map sends z to cay(z) = z²/N(z), which is z/conj(z) for every invertible z.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The kernel).**

$${(\forall z, \operatorname{invertible}\left(z\right) \Rightarrow \left(\operatorname{cay}\left(z\right) = 1 \Leftrightarrow \left({(\exists s, s \ne 0 \land z = s)} \lor \left(2 = 0 \land b = 0\right)\right)\right))} \land \left({(\forall z, \operatorname{invertible}\left(z\right) \Rightarrow \left(\operatorname{cay}\left(z\right) = 1 \Leftrightarrow {(\exists s, s \ne 0 \land z = s)}\right))} \Leftrightarrow \left(\neg {(2 = 0 \land b = 0)}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticNormOne/CayleyKernelRange.kernel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equation 2 = 0 speaks about the field, and s runs through its nonzero elements. If 2 = 0 and b = 0, every invertible element has the value one.

The clauses are Omega.QuadPoly.mem_ker_cayley_iff and cayley_ker_eq_scalars_iff.

**Theorem 1.2 (The range).**

$${(\forall w, {(\exists z, \operatorname{invertible}\left(z\right) \land \operatorname{cay}\left(z\right) = w)} \Leftrightarrow \left(\operatorname{N}\left(w\right) = 1 \land \left(\operatorname{invertible}\left(1 + w\right) \lor \left(w = -1 \land \left(b^{2} + 4 \cdot c \ne 0 \lor 2 = 0\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticNormOne/CayleyKernelRange.range_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonzero discriminant the second condition follows from the first one.

This is Omega.QuadPoly.mem_range_cayley_iff.

**Theorem 1.3 (When every element of norm one is a value).**

$${(\forall w, \operatorname{N}\left(w\right) = 1 \Rightarrow {(\exists z, \operatorname{invertible}\left(z\right) \land \operatorname{cay}\left(z\right) = w)})} \Leftrightarrow \left(b^{2} + 4 \cdot c \ne 0 \lor \left(2 = 0 \land \left(\neg {({(\exists s, s^{2} = c)})}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticNormOne/CayleyKernelRange.surjective_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The element s runs through the field.

This is Omega.QuadPoly.cayley_surjective_iff.

## References

- Truth anchor: `D5/S3/Algebra/QuadraticNormOne/CayleyKernelRange.kernel_iff`
- Truth anchor: `D5/S3/Algebra/QuadraticNormOne/CayleyKernelRange.range_iff`
- Truth anchor: `D5/S3/Algebra/QuadraticNormOne/CayleyKernelRange.surjective_iff`
