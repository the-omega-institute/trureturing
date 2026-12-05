# Almost-sure critical means and lower limits

## Abstract

For each prescribed previous row, one full-measure event gives the critical time averages and lower limits for every physical population.

**Theorem 1.1 (A common event for every physical preparation).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalMean.critical_mean_and_lower_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalMean.critical_mean_and_lower_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a prescribed previous row. For almost every acting-row stream under its row law, the following assertions hold for every preparation q with nonnegative coordinates and total population at most one, including the center. The Cesàro mean of the squared radius tends to zero, the lower limit of the squared radius is zero, the lower limit of the single-sheet purity is one quarter, and the Cesàro mean of the purity tends to one quarter.

The full-measure event records all three limiting row frequencies. The deterministic occupation estimate and purity limit theorem then apply on that event to every physical q.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalMean.critical_mean_and_lower_limit`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/PurityLimits](PurityLimits.md)
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw](RowLaw.md)
