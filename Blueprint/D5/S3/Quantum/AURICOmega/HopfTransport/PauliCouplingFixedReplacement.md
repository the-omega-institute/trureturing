# A fixed channel with uniform calibration and an incompatible cyclic record

## Abstract

A single fixed quantum replacement gives cyclic data outside the shared Pauli model.

**Theorem 1.1 (Uniform calibration does not determine the three cyclic expectations).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement.fixed_replacement_cyclic_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement.fixed_replacement_cyclic_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fixed channel sends any input matrix to its trace times the rank-one density matrix of the vector (1, −1, i, i)/2 in the product basis. For every trace-one input the two output marginals are each the maximally mixed qubit, and the four standard Bell outcomes in the shared Pauli frame have equal probability.

For the three forward cyclic settings, input each chosen positive Pauli eigenstate and then read the product of the same axes. The resulting means are 1, 1, and −1. Following the uniform compatibility theorem, the least common absolute correction compatible with a shared classical Pauli table is two thirds, and it is attained.

The construction uses the finite preparation channel with the same output state for every computational basis input. The local, Bell and cyclic measurements act on the actual output of this channel.

**Theorem 1.2 (No common Pauli table realizes the exact record).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement.no_shared_table`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement.no_shared_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The refuted claim asks for a nonnegative joint Pauli table with the three uniform calibrations and the actual cyclic means of the fixed channel. Any such exact table would realize the record at zero error, contradicting the attained two-thirds lower bound.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement.fixed_replacement_cyclic_separation`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement.no_shared_table`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleTolerance](PauliCouplingCycleTolerance.md)
- Dependency: [D5/S3/Quantum/Foundation/FinitePreparationChannel](../../Foundation/FinitePreparationChannel.md)
- Dependency: [D5/S3/Quantum/Information/EntanglementDistanceBellDiagonalRefutation](../../Information/EntanglementDistanceBellDiagonalRefutation.md)
- Dependency: [D5/S3/Quantum/Information/PartialTraceMutualInformation](../../Information/PartialTraceMutualInformation.md)
