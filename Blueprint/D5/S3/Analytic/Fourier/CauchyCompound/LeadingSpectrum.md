# Leading scalar Cauchy eigenvalues

## Abstract

Leading eigenvalue products and their shifted logarithmic chords on the closed signed interval.

**Theorem 1.1 (Compound radii and strict logarithmic chords for leading eigenvalue products).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/LeadingSpectrum.continuedCauchyCompoundOp_leadingEigenvalueProducts`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/LeadingSpectrum.continuedCauchyCompoundOp_leadingEigenvalueProducts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with the empty biorthogonal family. Each extension retains the old eigenlines and adjoins the preceding residual radius as a positive eigenvalue. The new residual radius lies strictly below it. Every nonzero spectral point distinct from the previously selected values is an eigenvalue whose eigenvectors lie in the current joint kernel of the left functionals. Its modulus is therefore bounded by the next selected value.

At positive order the full-label block gives the radius as the product of the previous values and the next residual radius. At order zero the determinant and spectral radius are one. For each positive order the existing strict convexity of the shifted log radius now gives strict convexity of the log of the leading product with the same shift. Both statements hold on the closed interval from −N to N for positive N and m.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/LeadingSpectrum.continuedCauchyCompoundOp_leadingEigenvalueProducts`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep](ResidualStep.md)
