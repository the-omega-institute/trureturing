# A balanced cell operator cannot share a norming contraction across all modulations

## Abstract

A balanced cell operator cannot share a norming contraction across all modulations

**Theorem 1.1 (Localized traces rule out simultaneous norming).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellRepeatedNorming.no_repeated_modulation_norming`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellRepeatedNorming.no_repeated_modulation_norming` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common norming contraction would force every positive eigenvector to have support disjoint from every negative eigenvector. The vanishing localized traces equate the corresponding positive and negative spectral masses.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellRepeatedNorming.no_repeated_modulation_norming`
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CauchyCellFourierSeparation](CauchyCellFourierSeparation.md)
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CauchyCellLocalizedTrace](CauchyCellLocalizedTrace.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/TraceNormEquality](../TraceClass/TraceNormEquality.md)
