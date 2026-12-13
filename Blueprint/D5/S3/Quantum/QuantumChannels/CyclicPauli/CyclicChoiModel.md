# Calibrated Choi rank tests

## Abstract

The cyclic Pauli double commutator has a normalized Choi operator with an explicit singlet and triplet decomposition.

**Theorem 1.1 (Transport to the singlet and triplet frame).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel.normalized_rank_test`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel.normalized_rank_test` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The physical Choi pairing transports by conjugation with a unitary matrix. This preserves the Frobenius norm and carries a matrix of rank at most two to another matrix of rank at most two. The normalized Choi pairing is the norm contribution minus the sector pairing contribution.

**Theorem 1.2 (A normalized rank-two test).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel.sharpWitness_unit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel.sharpWitness_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The singular support has one tilted singlet and triplet direction and one independent triplet direction. The complex phases fix the two off-diagonal entries in the first block. The construction gives an exact unit test for either calibrated frame.

**Theorem 1.3 (Positive semidefinite inputs and Choi tests).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel.amplify_psd_iff_rank_test`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel.amplify_psd_iff_rank_test` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expanding matrix units writes the amplified image of a pure input as a Choi congruence with normalization factor four. The congruences test exactly the matrices whose rank fits the reference system. Spectral decomposition extends the conclusion to every positive semidefinite input.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel.amplify_psd_iff_rank_test`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel.normalized_rank_test`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel.sharpWitness_unit`
- Dependency: [D5/S3/Quantum/Entanglement/EntanglementBreaking/ChoiCongruences](../../Entanglement/EntanglementBreaking/ChoiCongruences.md)
