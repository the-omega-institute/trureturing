# Signed cyclic qubit amplification

## Abstract

A circular triplet direction determines the negative endpoint of the cyclic Pauli qubit positivity interval.

**Theorem 1.1 (The sharp negative-ray Choi bound for rank-two tests).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.negative_normalizedChoi_rank_two_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.negative_normalizedChoi_rank_two_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Factor the test through an orthonormal basis of its adjoint range. The singlet overlap, triplet trace and triplet skew estimates use the same basis.

**Theorem 1.2 (A circular rank-two attainer).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.negative_choi_witness_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.negative_choi_witness_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The test combines the singlet coordinate with a projector onto a circular triplet line. Unitary transport and Frobenius normalization give the physical test.

**Theorem 1.3 (The exact negative-ray cutoff for a qubit reference).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.negative_qubit_amplification_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.negative_qubit_amplification_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rank-two Choi criterion transfers the bound and its attainer to all positive semidefinite inputs.

**Theorem 1.4 (The closed signed positivity interval for a qubit reference).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.cyclic_qubit_amplification_signed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.cyclic_qubit_amplification_signed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Join the negative and nonnegative cutoffs in the calibrated cyclic frame. At each endpoint the corresponding unit rank-two witness has zero Choi pairing.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.cyclic_qubit_amplification_signed_iff`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.negative_choi_witness_unit`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.negative_normalizedChoi_rank_two_floor`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.negative_qubit_amplification_iff`
- Dependency: [D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQubitPositivity](CyclicQubitPositivity.md)
