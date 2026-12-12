# The second moment at fixed Bell concurrence

## Abstract

The projected-area second moment of the Bell-diagonal CHSH half-score.

**Theorem 1.1 (Mean squared half-score for optimized spin CHSH).**

$$0\le c<1\implies \frac{\int_{S(c)}X(c,p)^2\,dp}{V(S(c))}=\frac{19c^2+22c+13}{27}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Moment.score_second_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ryszard Horodecki, Paweł Horodecki, Michał Horodecki (1995). *Violating Bell inequality by mixed spin-1/2 states - necessary and sufficient condition*. DOI: [10.1016/0375-9601(95)00214-N](https://doi.org/10.1016/0375-9601(95)00214-N). URL: <https://www.sciencedirect.com/science/article/pii/037596019500214N>.

*Commentary.*

For 0 ≤ c < 1, S(c) is the projected chart of one Bell corner and V is projected Lebesgue area. The Horodecki criterion identifies the spectral score X(c,p) with S_max/2, where S_max is optimized over unit Pauli spin settings. The orthonormal coordinates of CornerTransport.volume_intrinsic multiply area by √3. That factor multiplies the integral and its positive normalizing area, so it cancels. For 0 < c < 1 the physical fixed-concurrence locus consists of four corners with identical squared half-score laws under sign changes. Its normalized intrinsic two-area mean therefore equals the chart mean.

The six ordered sectors give identical integrals because the squared score is permutation invariant. In the sector with x ≥ y ≥ z, the score squared is x²+y². The orthogonal change of coordinates has determinant −1 and preserves area. It takes this sector to a triangle with a ≤ u ≤ b and 0 ≤ v ≤ 3(u−a), where a = √2(1+2c)/3 and b = (1+c)/√2. The integrand becomes u²+v². Integrating first in v gives 3u²(u−a)+9(u−a)³. With d = b−a, the remaining integral is 3a²d²/2+2ad³+3d⁴. Multiply by six and divide by V(S(c)) = (1−c)²/2. Substituting d = (1−c)/(3√2) gives the displayed polynomial.

At c = 0 the chart describes a boundary face with projected area 1/2. Its normalized area mean is 13/27, also the limit from positive c. The ambient conditional measure at C = 0 is normalized three-dimensional volume in the separable octahedron. As c tends to one from below, the mean tends to 2. At c = 1 the four Bell points each have score squared 2 and the intrinsic two-dimensional area vanishes.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Moment.score_second_moment`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution](Distribution.md)
