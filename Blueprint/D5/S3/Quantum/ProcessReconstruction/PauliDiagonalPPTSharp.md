# Realignment and faithfulness of Pauli-diagonal PPT probes

## Abstract

Sharp realignment bounds for Pauli-diagonal PPT probes on two qubits per party.

**Theorem 1.1 (Upper bound in terms of the least realignment singular value).**

Lean statement: `D5/S3/Quantum/ProcessReconstruction/PauliDiagonalPPTSharp.two_qubit_ppt_realignment_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/ProcessReconstruction/PauliDiagonalPPTSharp.two_qubit_ppt_realignment_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gurvir Singh (2026). *Ancilla Assisted Quantum Process Tomography using Bound entangled states*. URL: <https://arxiv.org/abs/2605.19182v3>.

*Commentary.*

For every normalized Pauli-diagonal PPT state on two four-dimensional parties, the trace norm of its realignment is at most 5/4 plus three times its least singular value. Positivity and positivity after partial transpose give the six-vertex sign inequalities used in the bound.

**Theorem 1.2 (Attainment throughout the interval).**

Lean statement: `D5/S3/Quantum/ProcessReconstruction/PauliDiagonalPPTSharp.two_qubit_ppt_realignment_attains`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/ProcessReconstruction/PauliDiagonalPPTSharp.two_qubit_ppt_realignment_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gurvir Singh (2026). *Ancilla Assisted Quantum Process Tomography using Bound entangled states*. URL: <https://arxiv.org/abs/2605.19182v3>.

*Commentary.*

For every a from 3/4 to 1, a mixture of the six-Bell witness and a uniform four-Bell state is normalized and PPT. Its realignment trace norm is 1/2 + a and its least singular value is a/3 − 1/4. This attains the bound at every least singular value from 0 to 1/12.

## References

- Truth anchor: `D5/S3/Quantum/ProcessReconstruction/PauliDiagonalPPTSharp.two_qubit_ppt_realignment_attains`
- Truth anchor: `D5/S3/Quantum/ProcessReconstruction/PauliDiagonalPPTSharp.two_qubit_ppt_realignment_bound`
- Dependency: [D5/S3/Quantum/Entanglement/PermutationCriteria/BellBlocks](../Entanglement/PermutationCriteria/BellBlocks.md)
- Dependency: [D5/S3/Quantum/Entanglement/Witness/RealignmentSchurBound](../Entanglement/Witness/RealignmentSchurBound.md)
- Dependency: [D5/S3/Quantum/ProcessReconstruction/EdgeRecordQueryChannels](EdgeRecordQueryChannels.md)
- Dependency: [D5/S3/Quantum/ProcessReconstruction/PauliDiagonalPPTTomography](PauliDiagonalPPTTomography.md)
- Dependency: [D5/S3/Quantum/Schatten/MatrixSimilarity](../Schatten/MatrixSimilarity.md)
