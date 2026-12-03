# Prime-power selection in quaternion divisibility gates

## Abstract

A prime-power flag selects a specified integer-quaternion divisibility gate in a decreasing list.

**Theorem 1.1 (The flag exponent bounds the enabled divisor exponents).**

Lean statement: `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.enabled_iff_flag_covers_index`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.enabled_iff_flag_covers_index` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a prime that divides neither the work spinor norm square nor the rotor norm square. Applying the quaternion norm to an exact transition gives a divisibility between prime powers after cancelling their coprime norm factors.

**Theorem 1.2 (The first enabled gate consumes the flag and writes its rotor).**

Lean statement: `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.select_gate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.select_gate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scan a decreasing list of gate indices that contains the selected index. The prime-power enabling criterion rejects every earlier gate. At the selected index the flag cancels, so determinism gives the unflagged quaternion product as the unique output.

The norm of the product remains coprime to the flag prime. For a table of rational unit phases this permits repeated phase writing on a separate integer work register.

**Theorem 1.3 (The selected rotor multiplies the normalized work phase).**

Lean statement: `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.select_normalized_phase`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.select_normalized_phase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each rotor, its squared norm is the square of its positive denominator. Choosing a flag prime greater than the denominators ensures that every gate obeys the enabling criterion. The real quaternion readout of the exact output is the product of the work readout and the selected unit rotor.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.enabled_iff_flag_covers_index`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.select_gate`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.select_normalized_phase`
