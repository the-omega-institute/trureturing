# Spectral radii of the continued Cauchy compound blocks

## Abstract

Power estimates and spectral comparison for the signed continued Cauchy compound.

**Theorem 1.1 (Assignment power estimates bound the chamber block radius).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyCompoundOp_blockRadius`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyCompoundOp_blockRadius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On an assignment, each selected eigenline contributes its eigenvalue raised to the power of the iterate. Each residual slot contributes the norm of the same power of the scalar residual restriction, with fixed projection and inclusion norms. The coordinate actions compose on pure products and then on the whole product space by density. Assignments with repeated line labels vanish in the signed sector. Summing the remaining terms and applying Gelfand's formula bounds the block radius above by the product of the selected moduli times the residual radius raised to the number of residual slots.

**Theorem 1.2 (The scalar residual has positive spectral radius).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyScalarOp_residualRadius_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyScalarOp_residualRadius_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At degree one beyond the number of selected eigenlines, each surviving block has a residual slot. A zero residual radius would force a zero radius on every such block. The finite block decomposition would then annihilate the compound eigenvector that attains its positive radius.

**Theorem 1.3 (The scalar residual restriction is compact).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyScalarOp_residual_isCompact`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyScalarOp_residual_isCompact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The kernel of the continued scalar operator belongs to complex product L², so its integral operator is Hilbert–Schmidt. Compactness restricts to the closed invariant range of the complementary projection.

**Theorem 1.4 (The full-label block has the exact scaled residual radius).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyCompoundOp_fullLabelRadius`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyCompoundOp_fullLabelRadius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At degree one beyond the number of selected lines, the full-label conjugacy identifies the chamber restriction with the scalar residual multiplied by the product of the eigenvalues. Conjugacy preserves the spectrum, and Gelfand's formula gives the scaling by the product of the eigenvalue moduli.

**Theorem 1.5 (Proper-subset blocks lie strictly below the full-label block).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyCompoundOp_properBlockRadius_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyCompoundOp_properBlockRadius_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume that the scalar residual radius is strictly smaller than each selected eigenvalue modulus. At degree one beyond the number of selected lines, a proper-subset block contributes one extra residual factor for each omitted line. The positive residual radius is strictly smaller than every replaced modulus, which gives the strict comparison.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyCompoundOp_blockRadius`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyCompoundOp_fullLabelRadius`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyCompoundOp_properBlockRadius_lt`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyScalarOp_residualRadius_pos`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius.continuedCauchyScalarOp_residual_isCompact`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompound/FullLabelBlock](FullLabelBlock.md)
