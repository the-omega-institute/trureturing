# When a quadratic algebra is a field

## Abstract

The algebra generated over the rational numbers by a root of t² = b t + c is a field exactly when b² + 4 c is not the square of a rational number.

An element of the algebra is a pair of scalars, written z = p + q t, where t² = b t + c. Its trace is 2 p + b q, its norm is N(z) = p² + b p q − c q², and the discriminant is b² + 4 c. Elements are compared coordinate by coordinate.

The first theorem holds over every commutative ring: a type with operations and a congruence relation up to which the ring laws hold. In the others the scalars are rational numbers, given as exact finite ratios compared by value.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Completing the square in the norm).**

$${(\forall b, c, p, q, 4 \cdot \operatorname{N}\left(p + q \cdot t\right) = {(2 \cdot p + b \cdot q)}^{2} - {(b^{2} + 4 \cdot c)} \cdot q^{2})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticFieldCriterion.four_mul_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.QuadPoly.four_mul_norm.

**Theorem 1.2 (The norm vanishes only at zero).**

$${(\forall b, c, {(\forall z, z \ne 0 \Rightarrow \operatorname{N}\left(z\right) \ne 0)} \Leftrightarrow {(\forall s, s^{2} \ne {(b^{2} + 4 \cdot c)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticFieldCriterion.norm_nonzero_iff_nonsquare` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If s² is the discriminant, the element (s − b)/2 + t is nonzero and has norm zero.

This is Omega.QuadPoly.norm_ne_zero_iff_nonsquare.

**Theorem 1.3 (Every nonzero element has an inverse).**

$${(\forall b, c, {(\forall z, z \ne 0 \Rightarrow {(\exists w, z \cdot w = 1)})} \Leftrightarrow {(\forall s, s^{2} \ne {(b^{2} + 4 \cdot c)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticFieldCriterion.inverses_iff_nonsquare` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The other field laws hold in every quadratic algebra, so the condition on the right decides whether the algebra is a field.

This is Omega.QuadPoly.exists_inverse_iff_nonsquare.

**Theorem 1.4 (Numbers between consecutive squares).**

$${(\forall n, k, s, \left(k^{2} < n \land n < {(k + 1)}^{2}\right) \Rightarrow s^{2} \ne n)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticFieldCriterion.between_squares_not_rational_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here n and k are natural numbers and s is rational. For k = 2 the theorem covers 5 and 8, the discriminants of t² = t + 1 and t² = 2.

This is Omega.Arithmetic.not_rational_square.

## References

- Truth anchor: `D5/S3/Algebra/QuadraticFieldCriterion.between_squares_not_rational_square`
- Truth anchor: `D5/S3/Algebra/QuadraticFieldCriterion.four_mul_norm`
- Truth anchor: `D5/S3/Algebra/QuadraticFieldCriterion.inverses_iff_nonsquare`
- Truth anchor: `D5/S3/Algebra/QuadraticFieldCriterion.norm_nonzero_iff_nonsquare`
