# A common Pauli table for a fixed two-qubit channel

## Abstract

Signed Pauli preparations and a uniform Bell difference experiment share one calibration table.

**Theorem 1.1 (One normalized table matches all the measured quantities).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell.universal_pauli_calibration`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell.universal_pauli_calibration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a completely positive trace-preserving two-qubit channel. For each nonidentity axis, balance the positive and negative Pauli eigenstate preparations and multiply the output sign by its preparation sign. Choose the two signs independently for a product measurement. For the identity axis, prepare the maximally mixed qubit and use the constant score one.

A nonnegative table on the sixteen pairs of Pauli labels has total mass one. Its marginals give the two local laws obtained by inverse Pauli transformation, and its sixteen product-character means match the signed measurements. Its XOR marginal is the observed input-output XOR law when the four Bell states are prepared equiprobably and measured in the same singlet-relative basis.

The diagonal of the Pauli process matrix supplies the joint table. The signed input sum isolates each diagonal transfer coefficient. Each Fourier coefficient of the Bell difference law uses the same diagonal transfer coefficient for a repeated Pauli axis. The singlet sign occurs at preparation and measurement and its square is one.

**Theorem 1.2 (The process diagonal is the same joint table).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell.operational_pauli_process_table`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell.operational_pauli_process_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the actual diagonal of the Pauli process matrix, indexed by the two local Pauli labels. This table is nonnegative and normalized, has the two signed-readout marginals and all the measured Pauli coefficients, and has the measured XOR law for uniform Bell inputs. Using the explicit table relates its entries to Kraus coefficients.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell.operational_pauli_process_table`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell.universal_pauli_calibration`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration](PauliCouplingReadoutCalibration.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../../Foundation/FiniteKrausRepresentation.md)
- Dependency: [D5/S3/Quantum/Information/EntanglementDistanceBellDiagonalRefutation](../../Information/EntanglementDistanceBellDiagonalRefutation.md)
- Dependency: [D5/S3/Quantum/QuantumChannels/SicKFidelity/SicKFidelityPauliWeight](../../QuantumChannels/SicKFidelity/SicKFidelityPauliWeight.md)
