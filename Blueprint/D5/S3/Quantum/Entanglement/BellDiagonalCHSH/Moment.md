# The second moment at fixed Bell concurrence

## Abstract

The conditional Bell-diagonal CHSH second moment.

**Theorem 1.1 (Mean squared optimized spin CHSH score).**

$$0<c<1\implies \frac{\int_{S(c)}X(c,p)^2\,dp}{V(S(c))}=\frac{19c^2+22c+13}{27}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Moment.score_second_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ryszard Horodecki, Paweł Horodecki, Michał Horodecki (1995). *Violating Bell inequality by mixed spin-1/2 states - necessary and sufficient condition*. DOI: [10.1016/0375-9601(95)00214-N](https://doi.org/10.1016/0375-9601(95)00214-N). URL: <https://www.sciencedirect.com/science/article/pii/037596019500214N>.

*Commentary.*

For real concurrence c with 0 < c < 1, S(c) is the chart of one Bell corner and V is projected Lebesgue area. The Horodecki criterion identifies the spectral score X(c,p) with S_max/2, where S_max is optimized over unit Pauli spin settings. The orthonormal coordinates of CornerTransport.volume_intrinsic multiply area by √3. That factor multiplies the integral and its positive normalizing area, so it cancels. The four corners have identical squared-score laws under the sign changes, so their union has the same normalized mean.

The six ordered sectors give identical integrals because the squared score is permutation invariant. In the sector with x ≥ y ≥ z, the score squared is x²+y². The area-preserving rotation takes this sector to a triangle with a ≤ u ≤ b and 0 ≤ v ≤ 3(u−a), where a = √2(1+2c)/3 and b = (1+c)/√2. The integrand becomes u²+v². Integrating first in v gives 3u²(u−a)+9(u−a)³. With d = b−a, the remaining integral is 3a²d²/2+2ad³+3d⁴. Multiply by six and divide by V(S(c)) = (1−c)²/2. Substituting d = (1−c)/(3√2) gives the displayed polynomial.

As c tends to zero through positive values, the mean tends to 13/27, the boundary-face mean. Ambient volume conditioned on C = 0 instead uses the full three-dimensional separable octahedron. As c tends to one from below, the mean tends to 2. At c = 1 the four Bell points each have score squared 2 and the intrinsic two-dimensional area vanishes.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Moment.score_second_moment`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution](Distribution.md)
