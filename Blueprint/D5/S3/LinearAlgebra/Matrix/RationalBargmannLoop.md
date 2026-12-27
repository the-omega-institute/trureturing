# The cyclic invariant of three rational vectors

## Abstract

The cyclic product of overlaps of three rational vectors of any length is a trace of projections, squares to the product of the squared overlaps and gives the normalized Gram determinant.

The vectors a, b and c have the same number n of rational coordinates, and n is any natural number. The number dot(a, b) is the sum of the products of their coordinates. Rational numbers are exact finite ratios compared by value.

The squared overlap is K(a, b) = dot(a, b)² / (dot(a, a) dot(b, b)). The cyclic invariant is B(a, b, c) = dot(a, b) dot(b, c) dot(c, a) / (dot(a, a) dot(b, b) dot(c, c)). The normalized Gram determinant G(a, b, c) is the determinant of the three by three matrix of pairings divided by the same denominator. The inverse of zero is zero, so the values are defined for all vectors.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Rescaling does not change the cyclic invariant).**

$${(\forall a, b, c, k, l, m, \left(\left(k \ne 0 \land l \ne 0\right) \land m \ne 0\right) \Rightarrow \operatorname{B}\left(k \cdot a, l \cdot b, m \cdot c\right) = \operatorname{B}\left(a, b, c\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.loop_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factors are rational numbers other than zero, of either sign. The invariant therefore depends only on the three lines.

This is Omega.Geometry.BargmannGram.RankOne.loop_scale.

**Theorem 1.2 (Rescaling does not change the normalized Gram determinant).**

$${(\forall a, b, c, k, l, m, \left(\left(k \ne 0 \land l \ne 0\right) \land m \ne 0\right) \Rightarrow \operatorname{G}\left(k \cdot a, l \cdot b, m \cdot c\right) = \operatorname{G}\left(a, b, c\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.gram_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.Geometry.BargmannGram.RankOne.gram_scale.

**Theorem 1.3 (The square of the cyclic invariant).**

$${(\forall a, b, c, \operatorname{B}\left(a, b, c\right)^{2} = \operatorname{K}\left(a, b\right) \cdot \operatorname{K}\left(b, c\right) \cdot \operatorname{K}\left(c, a\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.loop_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The overlaps determine the invariant up to its sign.

This is Omega.Geometry.BargmannGram.RankOne.loop_sq.

**Theorem 1.4 (The cyclic invariant as a trace).**

$${(\forall a, b, c, \operatorname{trace}\left(\operatorname{product}\left(\operatorname{P}\left(a\right), \operatorname{P}\left(b\right), \operatorname{P}\left(c\right)\right)\right) = \operatorname{B}\left(a, b, c\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.projection_loop_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

P(v) is the n by n matrix with entries v(i) v(j) / dot(v, v), the projection onto the line of v.

This is Omega.Geometry.BargmannGram.RankOne.trace_projection_triple.

**Theorem 1.5 (The determinant of a symmetric three by three matrix).**

$${(\forall x, y, z, p, q, s, \operatorname{det}\left(\operatorname{row}\left(x, p, s\right), \operatorname{row}\left(p, y, q\right), \operatorname{row}\left(s, q, z\right)\right) = x \cdot y \cdot z + 2 \cdot p \cdot q \cdot s - {(p^{2} \cdot z + q^{2} \cdot x + s^{2} \cdot y)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.symmetric_determinant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The entries lie in any commutative ring: a type with operations and a congruence relation up to which the ring laws hold. With the pairings of a, b and c as entries, the right side is the numerator of the normalized Gram determinant.

This is Omega.GramDeterminant.det3_symmetric.

**Theorem 1.6 (The normalized Gram determinant from the cyclic invariant).**

$${(\forall a, b, c, \left(\left(\operatorname{dot}\left(a, a\right) \ne 0 \land \operatorname{dot}\left(b, b\right) \ne 0\right) \land \operatorname{dot}\left(c, c\right) \ne 0\right) \Rightarrow \operatorname{G}\left(a, b, c\right) = 1 + 2 \cdot \operatorname{B}\left(a, b, c\right) - {(\operatorname{K}\left(a, b\right) + \operatorname{K}\left(b, c\right) + \operatorname{K}\left(c, a\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.gram_closed_form` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three vectors must be nonzero. For a zero vector the left side is zero and the right side need not be.

This is Omega.Geometry.BargmannGram.RankOne.gram_closed.

**Theorem 1.7 (The normalized Gram determinant is nonnegative).**

$${(\forall a, b, c, \operatorname{dot}\left(a, a\right) \ne 0 \Rightarrow 0 \le \operatorname{G}\left(a, b, c\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.gram_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The hypothesis on a comes from the applied theorem. For a = 0 the value is zero, so the bound holds there too.

This is Omega.Geometry.BargmannGram.RankOne.gram_nonneg.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.gram_closed_form`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.gram_nonnegative`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.gram_scale`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.loop_scale`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.loop_square`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.projection_loop_trace`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalBargmannLoop.symmetric_determinant`
