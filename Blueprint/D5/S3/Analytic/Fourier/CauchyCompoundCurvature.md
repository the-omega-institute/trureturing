# Log curvature of the continued Cauchy compound

## Abstract

Real derivatives and log curvature of the continued Cauchy determinant.

**Theorem 1.1 (First and second derivatives of the determinant).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundCurvature.continuedCauchyCompound_derivatives`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundCurvature.continuedCauchyCompound_derivatives` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For fixed ordered outer tuples, every signed parameter in [−N,N] lies in an open interval of positive real offsets. On a smaller closed interval times the closed unit cube the reciprocal factors and their first two derivatives are bounded. Differentiation under the ordered chamber integral gives the first derivative weighted by the score and the second derivative weighted by the squared score plus the reciprocal Hessian.

**Theorem 1.2 (Tilted Hessian and centered score square).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundCurvature.continuedCauchyCompound_logCurvature`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundCurvature.continuedCauchyCompound_logCurvature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The determinant has a positive parameter-independent prefactor and a positive normalizer. The logarithmic derivatives give equation (5), with the score as a signed difference of reciprocals and the Hessian as a sum of squares. The variance term is the mean of the centered score squared. https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711

**Theorem 1.3 (Strict curvature gap).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundCurvature.continuedCauchyCompound_logCurvature_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundCurvature.continuedCauchyCompound_logCurvature_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each paired reciprocal square bounds its quadratic polynomial in the signed coefficient. The sum of the paired linear terms is positive on the ordered chamber. The second and fourth power-sum comparisons against the untilted Vandermonde law give the strict quantitative gap in equation (6).

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundCurvature.continuedCauchyCompound_derivatives`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundCurvature.continuedCauchyCompound_logCurvature`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundCurvature.continuedCauchyCompound_logCurvature_gap`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompoundMoment](CauchyCompoundMoment.md)
