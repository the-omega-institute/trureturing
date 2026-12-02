# The physical pencil has the compact Helstrom measure

## Abstract

The physical pencil has the compact Helstrom measure.

**Theorem 1.1 (The spectral-measure identity).**

Lean statement: `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalPencilMeasureIdentity.exists_physicalPencilMeasure_eq_compactHelstromMeasure`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalPencilMeasureIdentity.exists_physicalPencilMeasure_eq_compactHelstromMeasure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary finite retained and environment index types, let X and R be positive semidefinite joint matrices, 1≤B, and R≤B X. The measure on [0,1] obtained by integrating the actual normalized filled-pencil spectral tests equals the pushforward by u↦u/B of H(u) du on [0,B], where H is the right partial-trace Helstrom gap. Its total mass is the Lebesgue integral over v>0 of the squared norm of the normalized residual. For every continuous real f on [0,1], the real quadratic form of f(U(v)) on that residual is integrable over v>0, and its integral equals the integral of f against the common measure. The transforms agree via the interior trace-log loss at t=s/(B+s) for s>0. This covers singular references, zero mass, and empty factors.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzPhysicalPencilMeasureIdentity.exists_physicalPencilMeasure_eq_compactHelstromMeasure`
- Dependency: [D5/S3/Analytic/Probability/CompactResolventMeasureUniqueness](../../../Analytic/Probability/CompactResolventMeasureUniqueness.md)
- Dependency: [D5/S3/Quantum/Divergence/ConditionalPencil/PetzIntegratedConditionalPencil](../../Divergence/ConditionalPencil/PetzIntegratedConditionalPencil.md)
- Dependency: [D5/S3/Quantum/Divergence/ConditionalPencil/PetzNormalizedConditionalPencil](../../Divergence/ConditionalPencil/PetzNormalizedConditionalPencil.md)
- Dependency: [D5/S3/Quantum/Recovery/DefectMoments/PetzCompactHelstromLaw](PetzCompactHelstromLaw.md)
- Dependency: [D5/S3/Quantum/Recovery/DefectMoments/PetzCompactSpectralLaw](PetzCompactSpectralLaw.md)
