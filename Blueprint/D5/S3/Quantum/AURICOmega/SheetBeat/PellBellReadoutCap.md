# Laboratory Bell bound for every finite Pell history

## Abstract

The bound uses the fixed trace-one Pell seed and retention 9/10 throughout the history.

**Theorem 1.1 (The signed-cross cap in the initial coordinates).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap.native_cross_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap.native_cross_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite list of chronological comoving rows bounds the absolute trace against four arms with unit-bounded weights.

**Theorem 1.2 (Rational Bell readout for every native gate list).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap.laboratory_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap.laboratory_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with the outer product of (2, 1, 1, −2) divided by ten, pinch at the fixed laboratory row, and trace-normalize each square. The signed Bell score has absolute value at most 14121/5000, including the empty list.

**Theorem 1.3 (Real Bell readout for the same protocol).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap.realLaboratory_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap.realLaboratory_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational laboratory proof transfers to the real matrix realization with the same Bell reader, initial state and retention.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap.laboratory_bound`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap.native_cross_bound`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap.realLaboratory_bound`
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryTransport](PellLaboratoryTransport.md)
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/PellPrefixCap](PellPrefixCap.md)
