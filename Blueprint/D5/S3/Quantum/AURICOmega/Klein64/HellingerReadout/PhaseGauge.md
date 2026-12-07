# Diagonal phase reduction

## Abstract

Diagonal phase reduction.

**Theorem 1.1 (Spanning forest of the nonzero entries).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/PhaseGauge.phase_forest_reduction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/PhaseGauge.phase_forest_reduction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a shortest walk to a root in each component of the nonzero support. A diagonal unitary makes the selected parent edges real and nonnegative while preserving the Frobenius norm of the positive spectral part.

**Theorem 1.2 (Twenty-one possible remaining phases).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/PhaseGauge.eight_label_phase_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/PhaseGauge.eight_label_phase_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For eight labels fix the phases of the seven edges from the first label, allowing zero entries on those edges. There are twenty-one upper-triangular positions left.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/PhaseGauge.eight_label_phase_bound`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/PhaseGauge.phase_forest_reduction`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum](Optimum.md)
