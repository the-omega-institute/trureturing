# A sharp Bell sampling obstruction from the local calibrations

## Abstract

Biased Bell inputs can obstruct the three calibration laws of a single channel.

**Theorem 1.1 (The larger Bell half-pair gives an attained calibration gap).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBiasedBell.biased_bell_calibration_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBiasedBell.biased_bell_calibration_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonuniform law on the four singlet-relative input labels, some nonidentity Pauli axis t splits the inputs into two pairs of unequal mass. Let M be the mass of the heavier pair. The channel averages two product unitary conjugations, related by simultaneous angle reversal. The choice of equal or opposite angles makes the heavier pair active.

For squared sine λ, both local Pauli laws have mass λ at t and 1−λ at the identity. The measured Bell XOR mass at t is 4Mλ(1−λ). Any nonnegative table with those marginals has XOR mass at t at most 2λ, because XOR t requires at least one local label t.

At λ=(2M−1)/(4M) the operational excess is (2M−1)²/(4M). This positive value is attained by the same channel that supplies both local laws and the Bell law. It is greatest among all angles and both sign choices at that axis.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBiasedBell.biased_bell_calibration_obstruction`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration](PauliCouplingReadoutCalibration.md)
- Dependency: [D5/S3/Quantum/Information/EntanglementDistanceBellDiagonalRefutation](../../Information/EntanglementDistanceBellDiagonalRefutation.md)
- Dependency: [D5/S3/Quantum/Information/Pauli/PauliMatrix](../../Information/Pauli/PauliMatrix.md)
- Dependency: [D5/S3/Quantum/ProcessReconstruction/HiddenProcessSemigroup](../../ProcessReconstruction/HiddenProcessSemigroup.md)
