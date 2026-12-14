# The next scalar Cauchy eigenline

## Abstract

The scalar spectral induction step on the full closed signed Cauchy parameter interval.

**Theorem 1.1 (The compound Perron data are supported on the full-label block).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.continuedCauchyCompoundOp_perron_fullLabel`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.continuedCauchyCompoundOp_perron_fullLabel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The compact scalar residual attains its positive radius. Its eigenvector maps into the block using every chosen line and one residual slot, giving a lower bound on the compound radius. The proper blocks lie strictly below this bound, so the right Perron vector lies in the full-label block and gives the reverse bound. The resolvent on each proper block makes the left Perron functional vanish on that block.

**Theorem 1.2 (The next positive scalar eigenvalue and strict residual gap).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.continuedCauchyScalarOp_extendBiorthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.continuedCauchyScalarOp_extendBiorthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full-label equivalence sends the compound Perron line back to a scalar eigenline at the positive residual radius. Restricting the normalized left Perron functional to that block and composing with the scalar residual projection gives the new left eigenfunctional. The extended family is biorthogonal. Peripheral uniqueness and line simplicity transfer from the compound, so the compact splitting lemma bounds the radius on the new common kernel strictly below the adjoined eigenvalue.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.continuedCauchyCompoundOp_perron_fullLabel`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyCompound/ResidualStep.continuedCauchyScalarOp_extendBiorthogonal`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompound/BlockRadius](BlockRadius.md)
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompound/PerronSimplicity](PerronSimplicity.md)
