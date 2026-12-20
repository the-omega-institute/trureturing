# Sharp cyclic qubit amplification

## Abstract

The cyclic Pauli double commutator has an exact positivity threshold with a qubit reference.

**Theorem 1.1 (The lowest unit-norm rank-two pairing at nonnegative amplitude).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQubitPositivity.sharp_normalizedChoi_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQubitPositivity.sharp_normalizedChoi_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compress to the orthogonal complement of the right kernel of the test matrix. The weighted dual vector depends on the overlap of that support with the singlet. A square remainder in the overlap gives the uniform bound for ranks zero, one and two.

**Theorem 1.2 (The exact positivity interval for a qubit reference).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQubitPositivity.cyclic_qubit_amplification_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQubitPositivity.cyclic_qubit_amplification_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative amplitude, positivity on the whole cone holds precisely up to the sharp cutoff. The exact rank-two pairing reaches zero at the cutoff. Above it a pure input produces a negative test value.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQubitPositivity.cyclic_qubit_amplification_iff`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQubitPositivity.sharp_normalizedChoi_floor`
- Dependency: [D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel](CyclicChoiModel.md)
