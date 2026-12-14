# Analyticity at the signed endpoints

## Abstract

Parameter analyticity of the continued Cauchy determinant and its logarithm for fixed admissible tuples.

**Theorem 1.1 (Analyticity of the actual determinant).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundAnalytic.continuedCauchyCompound_analyticAt`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundAnalytic.continuedCauchyCompound_analyticAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed pair of outer coordinates and a fixed parameter in the closed signed interval, take δ to be half the smaller positive scalar offset. In the complex ball of radius δ, each denominator has real part at least w + δ. The scalar integrand and its complex parameter derivative are dominated by 1/(w + δ)² and 2/(w + δ)³ on the positive half-line. Differentiation under the integral gives a holomorphic function. On the real axis its real part is the continued scalar Cauchy kernel, including when the two offsets coincide. The determinant expansion then gives analyticity on a real neighborhood at every point of the closed signed interval.

**Theorem 1.2 (Analyticity of the logarithm).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundAnalytic.continuedCauchyCompound_log_analyticAt`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundAnalytic.continuedCauchyCompound_log_analyticAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In positive dimension the compactification expresses the determinant as a positive scalar times the two positive outer Vandermondes and a positive ordered normalization. At each parameter in the closed signed interval, real analyticity composes with the logarithm at this positive value. Both endpoint statements use open real parameter neighborhoods for the fixed outer tuples. https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundAnalytic.continuedCauchyCompound_analyticAt`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundAnalytic.continuedCauchyCompound_log_analyticAt`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompoundMoment](CauchyCompoundMoment.md)
