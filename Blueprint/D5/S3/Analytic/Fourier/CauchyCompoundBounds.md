# Square-integrable Cauchy compounds

## Abstract

Bounds for the continued Cauchy compounds on the closed signed interval.

**Theorem 1.1 (Uniform separable scalar bound).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundBounds.abs_continuedCauchy_le_majorant`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundBounds.abs_continuedCauchy_le_majorant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For either sign of the parameter one denominator is bounded below by N and the other by the integration variable plus a positive outer coordinate. The weighted power bound near zero gives the inverse quarter power in that coordinate. The inverse-square tail contributes 1/N. https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711

**Theorem 1.2 (Square integrability on the chamber).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundBounds.continuedCauchyCompound_memLp`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundBounds.continuedCauchyCompound_memLp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The determinant expansion gives a factorial times a product of scalar majorants in the two tuples. Squaring introduces at most an inverse square root in each coordinate. Finite product integration gives an integrable bound on the product of the cubes, and hence on the product of the chambers.

**Theorem 1.3 (Pointwise positivity).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundBounds.continuedCauchyCompound_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundBounds.continuedCauchyCompound_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In positive degree both outer Vandermondes are positive by strict ordering. The compactification multiplies them by a positive normalization and scale.

**Theorem 1.4 (Separated Vandermonde lower bound).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundBounds.continuedCauchyCompound_vandermonde_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundBounds.continuedCauchyCompound_vandermonde_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each reciprocal factor in the compact integral is bounded below by one half. Integrating the resulting bound against the squared Vandermonde gives a positive constant uniform in the signed parameter and both outer tuples.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundBounds.abs_continuedCauchy_le_majorant`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundBounds.continuedCauchyCompound_memLp`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundBounds.continuedCauchyCompound_pos`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundBounds.continuedCauchyCompound_vandermonde_lower`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompoundMoment](CauchyCompoundMoment.md)
