# Finite Gram of the scaled Legendre tail

## Abstract

The exact scaled tail Gram and the spatial kernel built from the same Legendre columns.

**Theorem 1.1 (Scaled tail Gram and positive windows).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.tail_gram_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.tail_gram_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In Books #10399, equations (3) and (4), the cut ratio a gives the length k²(1 − a). Reflection contributes the diagonal Legendre signs, and the Jacobian gives the factor 1/k in each scaled column. The scaled Gram vanishes at coincident cuts. On a positive window it is positive definite. On a proper window its quadratic form is strictly below the full coefficient energy. The proof uses the frozen Legendre Parseval identity and polynomial uniqueness on both positive intervals.

**Theorem 1.2 (Spatial compression by the scaled kernel).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.spatial_compression_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.spatial_compression_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the open window, integrating the finite column kernel gives the sum of rank-one operators from those columns. Their spatial inner products recover the entries of the real scaled Gram. At zero length the spatial operator is zero.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.spatial_compression_factorization`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/ScaledLegendre.tail_gram_readout`
- Dependency: [D5/S3/Analytic/PolynomialL2Derivative](../../PolynomialL2Derivative.md)
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/NullDiamondKernelHS](../../../Quantum/Analysis/NullConeGravity/NullDiamondKernelHS.md)
