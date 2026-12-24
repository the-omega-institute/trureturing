# Nonvanishing of the signed Cauchy phase field

## Abstract

Nonvanishing of the signed Cauchy phase field

**Theorem 1.1 (The one-sided Cauchy density is measurable).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe.density_measurable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe.density_measurable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

Each branch of the density is measurable. The endpoint probe and the phase integral both use this fact.

**Theorem 1.2 (The one-sided Cauchy density is nonnegative for positive widths).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe.density_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe.density_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The density is zero at nonpositive frequencies. At positive frequencies it is the quotient of two positive quantities.

**Theorem 1.3 (The signed phase field is nonzero at every phase).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe.equalCellOscillation_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe.equalCellOscillation_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

A nonzero trace settles phases away from equal mass. At equal mass, normalized localized waves near the two endpoints recover the lag-one kernel values by dominated convergence. Their moduli differ.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe.density_measurable`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe.density_nonneg`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe.equalCellOscillation_ne_zero`
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CauchyCellLocalizedTrace](CauchyCellLocalizedTrace.md)
