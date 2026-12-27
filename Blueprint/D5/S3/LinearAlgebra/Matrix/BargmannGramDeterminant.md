# The normalised Gram value of three integer quadruples

## Abstract

Scalings of the normalised triple product and Gram value of three quadruples, and the Gram value over a common denominator.

The arguments a, b and c are quadruples of integers, with dot product dot(a, b) and squared length q(a) = dot(a, a). The squared normalised dot product is kappa(a, b) = dot(a, b)² / (q(a) q(b)). The normalised triple product is B(a, b, c) = dot(a, b) dot(b, c) dot(c, a) / (q(a) q(b) q(c)). The normalised Gram value is defined by the formula G(a, b, c) = 1 + 2B(a, b, c) − (kappa(a, b) + kappa(b, c) + kappa(c, a)).

Values are signed ratios of integers. A quotient with denominator zero is the undefined value, which is equal only to itself, so the two scaling laws also hold when a quadruple is zero.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The triple product).**

$${(\forall a, b, c, k, l, m, \left(\left(k \ne 0 \land l \ne 0\right) \land m \ne 0\right) \Rightarrow \operatorname{B}\left(k \cdot a, l \cdot b, m \cdot c\right) = \operatorname{B}\left(a, b, c\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/BargmannGramDeterminant.bargmann_triple_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factors k, l and m are integers of either sign, one for each quadruple.

This is Omega.Geometry.BargmannGram.bargmann3_scale.

**Theorem 1.2 (The normalised Gram value).**

$${(\forall a, b, c, k, l, m, \left(\left(k \ne 0 \land l \ne 0\right) \land m \ne 0\right) \Rightarrow \operatorname{G}\left(k \cdot a, l \cdot b, m \cdot c\right) = \operatorname{G}\left(a, b, c\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/BargmannGramDeterminant.gram_triple_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The value G is given by its formula. The factors enter it only through squares.

This is Omega.Geometry.BargmannGram.detGram3_scale.

**Theorem 1.3 (The value over a common denominator).**

$${(\forall a, b, c, \left(\left(a \ne zero \land b \ne zero\right) \land c \ne zero\right) \Rightarrow \operatorname{G}\left(a, b, c\right) = \frac{\operatorname{q}\left(a\right) \cdot \operatorname{q}\left(b\right) \cdot \operatorname{q}\left(c\right) + 2 \cdot \operatorname{dot}\left(a, b\right) \cdot \operatorname{dot}\left(b, c\right) \cdot \operatorname{dot}\left(c, a\right) - {(\operatorname{dot}\left(a, b\right)^{2} \cdot \operatorname{q}\left(c\right) + \operatorname{dot}\left(b, c\right)^{2} \cdot \operatorname{q}\left(a\right) + \operatorname{dot}\left(c, a\right)^{2} \cdot \operatorname{q}\left(b\right))}}{\operatorname{q}\left(a\right) \cdot \operatorname{q}\left(b\right) \cdot \operatorname{q}\left(c\right)})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/BargmannGramDeterminant.gram_triple_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here zero is the quadruple (0, 0, 0, 0). The numerator is the expansion of the determinant of the three by three matrix of dot products of a, b and c.

The three hypotheses are those of the library theorem. The identity does not need them, because both sides are the undefined value when a quadruple is zero, but the library does not state it without them.

This is Omega.Geometry.BargmannGram.detGram3_value.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BargmannGramDeterminant.bargmann_triple_scale`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BargmannGramDeterminant.gram_triple_scale`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BargmannGramDeterminant.gram_triple_value`
