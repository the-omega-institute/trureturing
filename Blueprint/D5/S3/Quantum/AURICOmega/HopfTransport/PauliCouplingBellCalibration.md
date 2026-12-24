# Bell calibration and the sharp shared Pauli tolerance

## Abstract

The same correlated phase channel under two operational Bell calibrations.

**Theorem 1.1 (Calibration of the noisy correlated phase channel).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBellCalibration.correlated_phase_bell_calibration`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBellCalibration.correlated_phase_bell_calibration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each use of the channel applies the same one-qubit phase gate on both qubits or its adjoint on both qubits, with equal weights. The channel also applies complete depolarization at a fixed weight between zero and one. The two local Pauli laws coincide and both cyclic signed records are zero.

A singlet input gives the identity Bell label before depolarization. A nonnegative joint table with that raw calibration must spend part of the XOR mass on the labels outside the identity and Z class. The remaining mass bounds the obstructing cycle sign. Explicit tables attain the least coordinatewise correction max(0, 1−2ε).

When each Bell input is chosen with probability one quarter and the score is the XOR of the input and output labels, the ideal branch fixes I and Z and swaps X and Y. The resulting XOR law equals the local law. An independent table on I and Z mixed with the uniform joint table realizes the exact zero record in either direction.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBellCalibration.correlated_phase_bell_calibration`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber](PauliCouplingCycleFiber.md)
- Dependency: [D5/S3/Quantum/Information/EntanglementDistanceBellDiagonalRefutation](../../Information/EntanglementDistanceBellDiagonalRefutation.md)
- Dependency: [D5/S3/Quantum/Information/Pauli/PauliMatrix](../../Information/Pauli/PauliMatrix.md)
- Dependency: [D5/S3/Quantum/ProcessReconstruction/HiddenProcessSemigroup](../../ProcessReconstruction/HiddenProcessSemigroup.md)
