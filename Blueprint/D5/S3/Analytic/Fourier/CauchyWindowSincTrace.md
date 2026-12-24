# Shifted sinc-square energy

## Abstract

A lower bound for the positive-frequency energy of a shifted sinc square.

**Theorem 1.1 (Exponential weight on the positive ray).**

$$\forall r,R:\mathbb{R}, 0< r\implies 0< R\implies r \cdot \exp (-r \cdot R) \cdot (\pi -\frac{2}{R}) \le \int_{0}^{\infty} r \cdot \exp (-r \cdot s) \cdot \operatorname{sinc}\left(s-R\right)^{2} ds$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyWindowSincTrace.shifted_sinc_sq_energy_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sinc function is sin(t)/t with value one at zero. On the band of radius R about the shift, evenness pairs the two exponential weights and bounds their mean below by the weight at the center. Each tail of the full-line sinc-square mass pi is at most 1/R by integration of the inverse square.

For a Cauchy probability window of half-width A, set r = 2/A and R = pi times a positive integer. The integral then gives the quadratic form of the corresponding plane wave on the rescaled unit window.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyWindowSincTrace.shifted_sinc_sq_energy_ge`
- Dependency: [D5/S3/Analytic/Fourier/CauchyWindowDeficit](CauchyWindowDeficit.md)
- Dependency: [D5/S3/TotalVariation/Asymptotics/StatLeanFourierCore](../../TotalVariation/Asymptotics/StatLeanFourierCore.md)
