# Nonnegative quadratic forms in two variables over an ordered ring

## Abstract

Exact criteria over any linearly ordered commutative ring for a binary quadratic form to be nonnegative everywhere, by the discriminant and by the coefficients.

The coefficients a, b, c and the variables x, y lie in an ordered ring. No division is used. The middle coefficient is b, so the discriminant is b² − 4ac.

An ordered ring means a linearly ordered commutative ring. It is given by its operations, a relation that plays the part of equality and up to which the laws hold, and an order. The integers and the exact finite ratios, compared by value, are examples.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The discriminant criterion).**

$${(\forall a, b, c, 0 < a \Rightarrow \left({(\forall x, y, 0 \le a \cdot x^{2} + b \cdot x \cdot y + c \cdot y^{2})} \Leftrightarrow b^{2} - 4 \cdot a \cdot c \le 0\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/OrderedRingBinaryForm.nonnegative_iff_discriminant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only the coefficient a is assumed to be positive.

The two directions are Omega.OrderedRingOps.discrim_le_zero_of_nonneg and nonneg_of_discrim_le_zero.

**Theorem 1.2 (The criterion for arbitrary coefficients).**

$${(\forall a, b, c, {(\forall x, y, 0 \le a \cdot x^{2} + b \cdot x \cdot y + c \cdot y^{2})} \Leftrightarrow \left(\left(0 \le a \land 0 \le c\right) \land b^{2} \le 4 \cdot a \cdot c\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/OrderedRingBinaryForm.nonnegative_iff_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a = 0 the last condition says b² ≤ 0, so b = 0.

This is Omega.OrderedRingOps.binaryForm_nonneg_iff.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OrderedRingBinaryForm.nonnegative_iff_coefficients`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OrderedRingBinaryForm.nonnegative_iff_discriminant`
