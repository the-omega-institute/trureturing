# The next scalar Cauchy eigenline

## Abstract

The scalar spectral induction step on the full closed signed Cauchy parameter interval.

**Theorem 1.1 (The full-label block gives the compound radius and right Perron support).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.continuedCauchyCompoundOp_perron_fullLabel`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.continuedCauchyCompoundOp_perron_fullLabel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The compact scalar residual attains its positive radius. Its eigenvector maps into the block using every chosen line and one residual slot, giving a lower bound on the compound radius. The proper blocks lie strictly below this bound, so every right Perron eigenvector is fixed by the full-label projection. A nonzero right Perron eigenvector gives the reverse bound.

**Theorem 1.2 (The next positive scalar eigenvalue and strict residual gap).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.continuedCauchyScalarOp_extendBiorthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.continuedCauchyScalarOp_extendBiorthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full-label equivalence sends the compound Perron line back to a scalar eigenline at the positive residual radius. Restricting the normalized left Perron functional to that block and transporting it through the equivalence gives a left eigenfunctional on the scalar residual. Composing with the scalar residual projection gives the new left eigenfunctional of the extended biorthogonal family. Peripheral uniqueness and the ordinary eigenline transfer from the compound, giving a strict gap on the invariant kernel of the transported functional. The conjugacy with the new residual restriction transfers that gap to the extended family.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.continuedCauchyCompoundOp_perron_fullLabel`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.continuedCauchyScalarOp_extendBiorthogonal`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius](BlockRadius.md)
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompound/PerronSimplicity](PerronSimplicity.md)
