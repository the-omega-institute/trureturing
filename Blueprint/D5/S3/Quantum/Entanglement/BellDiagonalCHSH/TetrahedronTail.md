# The Bell-diagonal CHSH volume tail

## Abstract

The strict spin CHSH tail under uniform Bell-diagonal volume.

Let T be the physical Bell-diagonal correlation tetrahedron in ℝ³, defined by the nonnegativity of all four Bell weights. With three-dimensional Lebesgue measure V, set F(b) = V({t ∈ T | scoreSq(t) > b²}) / V(T). The squared score is the sum of the two largest squared correlation magnitudes, so F(b) is the strict upper tail of half the optimized spin CHSH score for the nonnegative thresholds below. [Source statement](https://github.com/the-omega-institute/trureturing/issues/43696#issuecomment-7651806622)

**Theorem 1.1 (Integral and closed form on the closed threshold interval).**

$$1\le b\le\sqrt{2}\implies F(b)=9\int_{b/\sqrt{2}}^{1} (1-x)(x-\sqrt{b^2-x^2}) dx=\frac{3}{2}+3b^3/\sqrt{2}-\frac{3}{2}(2b^2+1)\sqrt{b^2-1}-\frac{9}{2}b^2(arcsin(1/b)-\pi/4)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/TetrahedronTail.volumeTail_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ryszard Horodecki, Paweł Horodecki, Michał Horodecki (1995). *Violating Bell inequality by mixed spin-1/2 states - necessary and sufficient condition*. DOI: [10.1016/0375-9601(95)00214-N](https://doi.org/10.1016/0375-9601(95)00214-N). URL: <https://www.sciencedirect.com/science/article/pii/037596019500214N>.

*Commentary.*

The Horodecki criterion supplies the spectral interpretation of scoreSq. The volume derivation gives V(T) = 8/3 by integrating affine rectangular sections. Permutations and even sign flips give 24 equal-volume chambers up to null order ties. In the chamber (x, −y, z) with x ≥ y ≥ z ≥ 0, the strict tail gives b/√2 < x ≤ 1 and √(b²−x²) < y ≤ x. The z interval is [x+y−1, y].

At b = 1 the result is 3/2 + 3√2/2 − 9π/8. At b = √2 the strict event is empty and the volume tail is zero.

Both threshold bounds are needed for the displayed formula. These written examples are uncompiled in Lean. At b = 0, Lean's real square root vanishes on −x², giving 9∫₀¹ x(1−x) dx = 3/2, while F(0) ≤ 1 by normalization. At b = 2, each physical correlation magnitude is at most 1, so scoreSq ≤ 2 < 4 and F(2) = 0. The integral from √2 to 1 is negative because the limits are reversed and (1−x)(x−√(4−x²)) > 0 for 1 < x < √2, with both factors negative there.

**Theorem 1.2 (Cubic decay at the upper endpoint).**

$$b\to(\sqrt{2})^-\implies F(b)/(2-b^2)^3\to\frac{3}{64}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/TetrahedronTail.volumeTail_cubic_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The approach is through real thresholds strictly below √2. Rationalizing the square-root difference bounds F(b) between 3(1−b/√2)³ and the same quantity times a factor tending to one. Dividing by (2−b²)³ gives the constant 3/64.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/TetrahedronTail.volumeTail_cubic_limit`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/TetrahedronTail.volumeTail_exact`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice](Slice.md)
