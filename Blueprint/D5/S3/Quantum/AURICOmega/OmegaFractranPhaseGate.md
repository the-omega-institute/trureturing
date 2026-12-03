# Prime-power selection in quaternion divisibility gates

## Abstract

A prime-power flag selects a specified integer-quaternion divisibility gate in a nonincreasing list.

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

Scan a nonincreasing list that contains the selected index. The prime-power enabling criterion rejects every gate before the first occurrence of that index. The flag cancels there, so determinism gives the unflagged quaternion product as the unique output.

The norm of the product remains coprime to the flag prime, so the updated integer work value can be used in subsequent applications of the selection theorem.

**Theorem 1.3 (The selected rotor multiplies the normalized work phase).**

Lean statement: `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.select_normalized_phase`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.select_normalized_phase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each rotor in the list has squared norm equal to the square of its denominator, which is coprime to the flag prime. A prime above the table's denominator budget suffices. Normalizing the unique output using its norm gives the product of the normalized work quaternion and the selected unit rotor.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.enabled_iff_flag_covers_index`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.select_gate`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate.select_normalized_phase`
