# Fourth-root spectral transfer

## Abstract

Fourth-root spectral transfer derivative and strict qubit mixing.

This spectral calculation concerns the single embedding of Gibilisco and Isola in Conjecture 4.2, arXiv:math-ph/0407007v2, Section 4.3. The geometric identification of the ratio with the scalar curvature of the pullback metric is a separate assertion.

**Definition 1.1 (Spectral ratio with two variable masses).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.pairRatio`

*Formalization.* `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.pairRatio` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paolo Gibilisco; Tommaso Isola (2005). *On the monotonicity of scalar curvature in classical and quantum information geometry*. DOI: [10.1063/1.1834693](https://doi.org/10.1063/1.1834693). URL: <https://arxiv.org/abs/math-ph/0407007v2>.

*Commentary.*

For a and b the variable masses, take their fourth roots and append the fixed roots z. Write s_j for the sum of jth powers of all n roots, T = 2 n s_2 + s_1^2, and Q = 2 n s_4 + 4 s_1 s_3 + 3 s_2^2. The ratio is ((T^2 - Q) s_6 - 6 T s_8 + 18 s_10) / (16 s_6^2).

**Definition 1.2 (Polynomial factor of the derivative).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.transferPolynomial`

*Formalization.* `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.transferPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paolo Gibilisco; Tommaso Isola (2005). *On the monotonicity of scalar curvature in classical and quantum information geometry*. DOI: [10.1063/1.1834693](https://doi.org/10.1063/1.1834693). URL: <https://arxiv.org/abs/math-ph/0407007v2>.

*Commentary.*

The two variable roots are x and y. Let N be the numerator of the ratio. Replace the variation of each power sum by its cleared pair derivative divided by x - y. The product rule gives the factor s_6 times the variation of N minus 2 N times the variation of s_6.

**Theorem 1.3 (Exact derivative along an equalizing transfer).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.pairRatio_hasDerivAt`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.pairRatio_hasDerivAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paolo Gibilisco; Tommaso Isola (2005). *On the monotonicity of scalar curvature in classical and quantum information geometry*. DOI: [10.1063/1.1834693](https://doi.org/10.1063/1.1834693). URL: <https://arxiv.org/abs/math-ph/0407007v2>.

*Commentary.*

At a transfer parameter t for which both masses a-t and b+t are positive, let x and y be their fourth roots. The derivative of the ratio is (x - y) times the transfer polynomial divided by 64 x^3 y^3 s_6^3. This holds for an arbitrary finite vector of fixed real roots and includes x = y.

**Theorem 1.4 (Strict increase under qubit mixing).**

Lean statement: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.qubit_strict_mix`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.qubit_strict_mix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Paolo Gibilisco; Tommaso Isola (2005). *On the monotonicity of scalar curvature in classical and quantum information geometry*. DOI: [10.1063/1.1834693](https://doi.org/10.1063/1.1834693). URL: <https://arxiv.org/abs/math-ph/0407007v2>.

*Commentary.*

With no remaining roots, let a > b > 0 and 0 < w < 1. The ratio strictly increases when the pair (a,b) is replaced by ((1-w)a+wb,(1-w)b+wa). The two-variable transfer polynomial factors into 4(x+y) times a degree-sixteen polynomial with positive coefficients. The derivative is positive before the midpoint, and interchanging the two masses covers weights above one half.

## References

- Truth anchor: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.pairRatio`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.pairRatio_hasDerivAt`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.qubit_strict_mix`
- Truth anchor: `D5/S3/Geometry/AlphaGeometry/FourthRootSpectralTransfer.transferPolynomial`
