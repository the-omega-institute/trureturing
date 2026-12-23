# Three-point spectral increments

## Abstract

Adjacent finite spectral-loss increments have ordered band-edge ratios.

**Theorem 1.1 (Ordered spectral increment ratios and affine contrast separation).**

Lean statement: `D5/S3/Analytic/Asymptotics/SpectralIncrementRatio.spectral_increment_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/SpectralIncrementRatio.spectral_increment_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let w(i) be nonnegative weights on a finite index type and |v(i)| ≤ 1. For L(x)=∑ᵢ w(i)(1−cos(xv(i))) and D(x)=1−cos(x), every 0≤u<s<t≤π satisfies (L(s)−L(u))(D(t)−D(s))≤(L(t)−L(s))(D(s)−D(u)). If the weights sum to one, the corresponding inequality for the probability loss P(x)=1−[(∑ᵢ w(i)cos(xv(i)))²+(∑ᵢ w(i)sin(xv(i)))²] uses D(x)=1−cos(2x) and holds for 0≤u<s<t≤π/2.

In this probability window, put c=(D(s)−D(u))/(D(t)−D(u)) and r=(s−u)/(t−u). For any c≤ρ≤r, the contrast C(f)=f(s)−ρf(t)−(1−ρ)f(u) satisfies C(fC)≤0<C(fM) for fC(x)=bC+gC P(x) and fM(x)=bM+gM(1−exp(−ax)), where the offsets bC and bM are arbitrary, gC≥0, gM>0 and a>0.

For a fixed magnitude a in [0,1], the derivative of a cos(ax) sin(x)−cos(x) sin(ax) equals (1−a²)sin(ax)sin(x)≥0 on [0,π]. The expression vanishes at zero, so sin(ax)/sin(x) is nondecreasing on (0,π). Cauchy's mean value theorem identifies each interval's increment ratio with a derivative ratio at an interior point. The interior points are ordered because their intervals are adjacent. Summing the resulting cross-multiplied inequality with nonnegative weights gives the finite spectral comparison.

The probability autocorrelation formula gives pair weights w(i)w(j) and frequencies (v(i)−v(j))/2 in the same unit band, with time doubled. The probability increment inequality then places the middle value below the band-edge chord. Probability loss is nondecreasing within the window, so increasing the contrast coefficient from c to ρ preserves the closed-system sign. Strict convexity of the exponential places the Markov loss strictly above its elapsed-time chord at the middle sample. Both affine offsets cancel because the three contrast coefficients sum to zero.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/SpectralIncrementRatio.spectral_increment_ratio`
- Dependency: [D5/S3/Analytic/Asymptotics/SpectralProbabilityMinimax](SpectralProbabilityMinimax.md)
