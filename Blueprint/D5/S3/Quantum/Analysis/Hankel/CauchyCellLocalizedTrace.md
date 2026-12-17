# Measurable localizations of the Cauchy trace

## Abstract

Measurable localizations of the Cauchy trace

**Theorem 1.1 (Cell localization is multiplication by an indicator).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellLocalizedTrace.localizeCell_ae`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellLocalizedTrace.localizeCell_ae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The bounded localization operator keeps a representative on the measurable test set and gives zero elsewhere.

**Theorem 1.2 (The localized trace reads the mass imbalance).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellLocalizedTrace.localized_trace_equalCellOscillation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellLocalizedTrace.localized_trace_equalCellOscillation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The expectation of a localization in each unit wave is the measure of that set in the cell. Multiplying by the alias-mass imbalance gives the signed trace, which vanishes at equal mass.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellLocalizedTrace.localizeCell_ae`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellLocalizedTrace.localized_trace_equalCellOscillation`
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CauchyCellOscillation](CauchyCellOscillation.md)
