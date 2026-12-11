# Polynomial projection for the rational Cauchy kernel

## Abstract

A common polynomial input projection for Cauchy kernel restrictions.

**Theorem 1.1 (A common rank bound and relative Hilbert–Schmidt residual).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyInputProjection.cauchy_input_projection`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyInputProjection.cauchy_input_projection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a bounded real interval partitioned almost everywhere into n measurable cells. Each cell lies within distance a/2 of its chosen center, with a positive. The orthogonal projection onto the span of the first m centered monomials on each cell, extended by zero, has rank at most m times n.

On complex L2 of the real line, the operator L uses the rational Cauchy kernel with denominator 2*pi*(a-i*(u-v)), with the input interval and output set imposed by indicators. For every output set whose restricted kernel belongs to L2 of the product measure, this same projection J bounds the squared Hilbert–Schmidt norm of L times (1-J) by (1/4)^m times that of L. The full real line and the exterior of the interval use the same input space and projection.

In each cell the finite geometric sum gives a polynomial row approximation. Its remainder is the exact Cauchy row multiplied by the mth power of the expansion ratio, whose modulus is at most 1/2. Conjugating the coefficients gives an approximation to the row representing the integral functional. Best approximation and a Hilbert basis sum transfer this row estimate to the operator.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyInputProjection.cauchy_input_projection`
- Dependency: [D5/S3/Observer/HilbertGeometry/HilbertPathFundamentalTheorem](../../Observer/HilbertGeometry/HilbertPathFundamentalTheorem.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/IntegralKernelGram](../../Quantum/Analysis/Wigner/IntegralKernelGram.md)
