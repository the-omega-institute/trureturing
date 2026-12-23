# Inverse-square spectral width

## Abstract

Inverse-square spectral width

**Theorem 1.1 (Inverse-square quadratic form width).**

Lean statement: `D5/S3/Quantum/Matrix/Jacobi/SeparatedInverseSquareKernel.inverse_square_width`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Jacobi/SeparatedInverseSquareKernel.inverse_square_width` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For ordered real frequencies with successive gaps at least δ > 0 on the first N indices, take real coefficient vectors c,d,e with ∑ cᵢ² = ∑ dᵢ² + ∑ eᵢ². The absolute value of the off-diagonal sum of (cᵢcⱼ−dᵢdⱼ−eᵢeⱼ)/(λᵢ−λⱼ)² is at most π²/(2δ²) times ∑ cᵢ². Integrate the exponential bounds against s on the positive half-line. Equal diagonal weights cancel and the geometric series over odd multiples of δ evaluates the integrated width.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Jacobi/SeparatedInverseSquareKernel.inverse_square_width`
- Dependency: [D5/S3/Analytic/WallisRemainder/Measure](../../../Analytic/WallisRemainder/Measure.md)
- Dependency: [D5/S3/Quantum/Matrix/Jacobi/SeparatedExponentialKernel](SeparatedExponentialKernel.md)
