# Four-label obstruction to the phase-free formula

## Abstract

Four-label obstruction to the phase-free formula.

**Theorem 1.1 (A positive Gram matrix with indefinite entrywise modulus).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.four_label_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.four_label_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the Gram matrix of the four real unit vectors at angles zero, a quarter of pi, half pi, and three quarters of pi. Its entrywise modulus has eigenvalue one minus the square root of two on the alternating-sign vector.

**Theorem 1.2 (Failure of the zero-phase value on four labels).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.result`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The squared entry magnitudes of the normalized signed Gram matrix give a probability table realized by a density matrix with squared Hellinger distance zero. Its zero-phase matrix has Frobenius norm one and a nonzero negative part. The positive part has norm strictly below one, so the zero-phase formula gives a strictly positive value.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.four_label_obstruction`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.result`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum](Optimum.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/FourStateCycleGram](../../../Information/GramGeometry/FourStateCycleGram.md)
