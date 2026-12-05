# Rational rank-one Gram images by payload dimension

## Abstract

The rational rank-one image of two sheets with k payload coordinates is classified by the deficit 1-x^2-z^2 for every k, including k = 0, and only k = 3 and k = 4 give the image of four coordinates.

A point (x,z) is pure preparable with k payload coordinates when two rational vectors u, v of length k satisfy x = 2 u.v / d and z = (u.u - v.v) / d for d = u.u + v.v positive. The deficit of (x,z) is 1-x^2-z^2.

**Theorem 1.1 (The image for every payload dimension).**

Lean statement: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64PayloadGramImage.pure_image_classification`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64PayloadGramImage.pure_image_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With no coordinate no point occurs, since the Gram trace is zero. With one coordinate the deficit is zero. With two it is a rational square. With three or four it is a sum of three rational squares. From five on every point of the closed rational disk occurs. Lagrange's identity gives the deficit times the squared Gram trace as the squared norm of the wedge of u and v. In dimension three the cross product with a rational perpendicular of a target vector realizes any sum of three squares, and the pair (0,1) covers the negative pole. In dimension four the quaternion form of the rank-one reachability criterion gives the same image, and four rational squares fill the disk from five coordinates on. The statement has no hypothesis; the five clauses cover every k.

**Theorem 1.2 (Only three and four coordinates give the four-coordinate image).**

Lean statement: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64PayloadGramImage.samePureImage_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64PayloadGramImage.samePureImage_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every k, including k = 0, the pure preparable points with k coordinates are those with four coordinates exactly when k is three or four. The statement has no hypothesis. The point (1/2,0) has deficit 3/4, a sum of three squares but neither zero nor a rational square. The point (0,1/4) has deficit 15/16; four times its square roots would write 15 as three rational squares, which Legendre's criterion excludes, while five coordinates reach it. With no coordinate nothing is preparable, while (1/2,0) is preparable with four.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64PayloadGramImage.pure_image_classification`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64PayloadGramImage.samePureImage_iff`
- Dependency: [D5/S3/QuadraticForms/LegendreThreeSquares](../../../QuadraticForms/LegendreThreeSquares.md)
- Dependency: [D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability](Klein64RationalPureReachability.md)
