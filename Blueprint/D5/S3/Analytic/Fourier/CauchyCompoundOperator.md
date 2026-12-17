# The continued Cauchy compound operator

## Abstract

Compactness, positivity, and strict spectral chords of the continued Cauchy compound operators.

**Theorem 1.1 (Integral action on complex L²).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_ae`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_ae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The kernel acts by integration against the input function for almost every output tuple.

**Theorem 1.2 (Compactness).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_isCompact`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_isCompact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Square integrability gives a Hilbert–Schmidt operator, which is compact.

**Theorem 1.3 (Adjoint under sign reversal).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_adjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_adjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The kernel is real, so the adjoint uses the transpose kernel. Transposing the scalar entries exchanges the two offsets and reverses the sign of the parameter.

**Theorem 1.4 (Closedness of the real positive cone).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.isClosed_realPositiveCone`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.isClosed_realPositiveCone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cone consists of functions with zero imaginary part and nonnegative real part almost everywhere. Norm convergence in complex L² gives convergence in measure and a subsequence converging almost everywhere. The scalar cone is closed.

**Theorem 1.5 (Cone preservation).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_preservesCone`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_preservesCone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The strictly positive real kernel maps the real positive cone into itself.

**Theorem 1.6 (Positivity improvement).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_improvesCone`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_improvesCone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero vector in the cone has a strictly positive image almost everywhere. An integral of a nonnegative kernel section times the input can vanish only when the input vanishes almost everywhere.

**Theorem 1.7 (Vandermonde lower bound in cone order).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_vandermonde_subinvariant`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_vandermonde_subinvariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restrict the Vandermonde to the ordered chamber to obtain a nonzero vector g. If c is the separated kernel lower bound coefficient, then Tg dominates c times the squared L² norm of g times g.

**Theorem 1.8 (Uniform spectral radius lower bound).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_spectralRadius_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_spectralRadius_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Iteration of the cone inequality bounds the norms of powers from below. Gelfand's formula gives a positive lower bound uniform over the closed signed interval.

**Theorem 1.9 (Positive spectral radius).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_spectralRadius_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_spectralRadius_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The radius is positive for each positive compound degree at every parameter in the closed signed interval.

**Theorem 1.10 (Complex peripheral eigenvector).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_peripheralEigenvector`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_peripheralEigenvector` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complex spectrum attains the positive radius, and the compact Fredholm alternative gives an eigenvector there.

**Theorem 1.11 (Subinvariance of the pointwise modulus).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_modulus_subinvariant`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_modulus_subinvariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any nonzero complex eigenvector, its pointwise modulus defines a nonzero vector in the real positive cone. The integral triangle inequality shows that its image dominates its scaling by the modulus of the eigenvalue.

**Theorem 1.12 (Strictly positive right eigenvector).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_positiveRightEigenvector`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_positiveRightEigenvector` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let r be the positive real spectral radius. For s > r, apply the scaled Neumann series to the pointwise modulus of a peripheral eigenvector. Gelfand's formula gives summability, and the closed cone passes the geometric lower bound to the sum. Its norm grows without bound as s decreases to r. Compactness then gives a unit cone eigenvector at r from the normalized sums. Positivity improvement makes this eigenvector real and strictly positive almost everywhere.

**Theorem 1.13 (Strictly positive right and left eigenvectors).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_positivePerronPair`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_positivePerronPair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive compound degree and positive N and m, every b in the closed interval from −N to N admits a pair of unit eigenvectors for the operator and its adjoint at the same positive real spectral radius. Both eigenvectors are real and strictly positive almost everywhere. The adjoint is the operator at −b, and its powers have the same norms as the original powers, so their spectral radii agree.

**Definition 1.14 (Adjusted log spectral radius).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.adjustedCompoundLogRadius`

*Formalization.* `D5/S3/Analytic/Fourier/CauchyCompoundOperator.adjustedCompoundLogRadius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On the closed signed interval, take the logarithm of the real spectral radius of the determinant operator and subtract half the curvature floor times the squared parameter. The function is extended by zero outside the interval.

**Theorem 1.15 (Strict spectral chords on the closed interval).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_strictConvexOn_logSpectralRadius`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_strictConvexOn_logSpectralRadius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive compound degree and positive N and m, the adjusted log spectral radius is strictly convex on the entire interval from −N to N. The weighted geometric mean of the two right Perron functions belongs to complex L² by weighted arithmetic–geometric mean. Each endpoint Perron equation normalizes its kernel section to integral one. Applying weighted arithmetic–geometric mean to the normalized sections preserves the strict pointwise kernel chord after integration. Pairing with the middle operator’s positive left Perron function and cancelling the finite positive pairing gives the strict radius comparison.

https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.adjustedCompoundLogRadius`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_adjoint`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_ae`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_improvesCone`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_isCompact`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_modulus_subinvariant`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_peripheralEigenvector`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_positivePerronPair`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_positiveRightEigenvector`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_preservesCone`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_spectralRadius_lower`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_spectralRadius_pos`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_strictConvexOn_logSpectralRadius`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.continuedCauchyCompoundOp_vandermonde_subinvariant`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompoundOperator.isClosed_realPositiveCone`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompoundBounds](CauchyCompoundBounds.md)
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompoundSharpness](CauchyCompoundSharpness.md)
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/NullDiamondKernelHS](../../Quantum/Analysis/NullConeGravity/NullDiamondKernelHS.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Compact](../../Quantum/Analysis/TraceClass/Compact.md)
