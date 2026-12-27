# Spreads of three rational vectors

## Abstract

For rational vectors of any length the product of two side spreads exceeds the normalized Gram determinant by a square divided by a product of squared lengths, which bounds the vertex spread by one and gives the right-angle law for spreads.

The vectors a, b and c have the same number n of rational coordinates, and n is any natural number. The number dot(a, b) is the sum of the products of their coordinates. Rational numbers are exact finite ratios compared by value.

The spread is s(a, b) = 1 − dot(a, b)² / (dot(a, a) dot(b, b)). The normalized Gram determinant G(a, b, c) is the determinant of the three by three matrix of pairings divided by dot(a, a) dot(b, b) dot(c, c). The vertex spread at a is S(a, b, c) = G(a, b, c) / (s(a, b) s(c, a)). For vectors on a sphere it is the square of the sine of the angle at a.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The difference as a square over squared lengths).**

$${(\forall a, b, c, \left(\left(\operatorname{dot}\left(a, a\right) \ne 0 \land \operatorname{dot}\left(b, b\right) \ne 0\right) \land \operatorname{dot}\left(c, c\right) \ne 0\right) \Rightarrow \operatorname{s}\left(a, b\right) \cdot \operatorname{s}\left(c, a\right) - \operatorname{G}\left(a, b, c\right) = \frac{{(\operatorname{dot}\left(a, a\right) \cdot \operatorname{dot}\left(b, c\right) - \operatorname{dot}\left(a, b\right) \cdot \operatorname{dot}\left(c, a\right))}^{2}}{{(\operatorname{dot}\left(a, a\right) \cdot \operatorname{dot}\left(b, b\right))} \cdot {(\operatorname{dot}\left(c, c\right) \cdot \operatorname{dot}\left(a, a\right))}})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalVertexSpread.spread_product_sub_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.Geometry.BargmannGram.RankOne.spread_mul_sub_gram.

**Theorem 1.2 (The vertex spread lies between zero and one).**

$${(\forall a, b, c, \left(\left(\left(\operatorname{dot}\left(a, a\right) \ne 0 \land \operatorname{dot}\left(b, b\right) \ne 0\right) \land \operatorname{dot}\left(c, c\right) \ne 0\right) \land \left(\operatorname{s}\left(a, b\right) \ne 0 \land \operatorname{s}\left(c, a\right) \ne 0\right)\right) \Rightarrow \left(0 \le \operatorname{S}\left(a, b, c\right) \land \operatorname{S}\left(a, b, c\right) \le 1\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalVertexSpread.vertex_spread_mem_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The hypotheses come from the applied theorem. If a length or a spread at a is zero, S is zero and the bounds still hold.

This is Omega.Geometry.BargmannGram.RankOne.vertexSpread_mem_unit.

**Theorem 1.3 (A vertex spread of one is a right angle).**

$${(\forall a, b, c, \left(\left(\left(\operatorname{dot}\left(a, a\right) \ne 0 \land \operatorname{dot}\left(b, b\right) \ne 0\right) \land \operatorname{dot}\left(c, c\right) \ne 0\right) \land \left(\operatorname{s}\left(a, b\right) \ne 0 \land \operatorname{s}\left(c, a\right) \ne 0\right)\right) \Rightarrow \left(\operatorname{S}\left(a, b, c\right) = 1 \Leftrightarrow \operatorname{dot}\left(a, a\right) \cdot \operatorname{dot}\left(b, c\right) = \operatorname{dot}\left(a, b\right) \cdot \operatorname{dot}\left(c, a\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalVertexSpread.vertex_spread_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The condition on the right says that the parts of b and c orthogonal to a are orthogonal to each other.

This is Omega.Geometry.BargmannGram.RankOne.vertexSpread_eq_one_iff.

**Theorem 1.4 (The right-angle law for spreads).**

$${(\forall a, b, c, \left(\left(\operatorname{dot}\left(a, a\right) \ne 0 \land \operatorname{dot}\left(b, b\right) \ne 0\right) \land \operatorname{dot}\left(c, c\right) \ne 0\right) \Rightarrow \left(\operatorname{s}\left(b, c\right) = \operatorname{s}\left(a, b\right) + \operatorname{s}\left(c, a\right) - \operatorname{s}\left(a, b\right) \cdot \operatorname{s}\left(c, a\right) \Leftrightarrow \left(\operatorname{dot}\left(a, a\right) \cdot \operatorname{dot}\left(b, c\right) = \operatorname{dot}\left(a, b\right) \cdot \operatorname{dot}\left(c, a\right) \lor \operatorname{dot}\left(a, a\right) \cdot \operatorname{dot}\left(b, c\right) = -{(\operatorname{dot}\left(a, b\right) \cdot \operatorname{dot}\left(c, a\right))}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalVertexSpread.spread_right_angle_law_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first case on the right is the right angle at a. The second case occurs because spreads do not see the sign of a pairing. The sides may be degenerate. Only the hypothesis on a is needed. If b or c is zero, both sides hold.

This is Omega.Geometry.BargmannGram.RankOne.spread_pythagorean_iff.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalVertexSpread.spread_product_sub_gram`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalVertexSpread.spread_right_angle_law_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalVertexSpread.vertex_spread_eq_one_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalVertexSpread.vertex_spread_mem_unit`
