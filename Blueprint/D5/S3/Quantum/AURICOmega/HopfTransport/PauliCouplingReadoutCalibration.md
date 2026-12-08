# Sharp calibration of Pauli readouts

## Abstract

Cross-axis Pauli readouts control total variation at common row, column and XOR distributions.

**Theorem 1.1 (Sharp variation bound at equal marginal and XOR distributions).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.fixed_readout_sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.fixed_readout_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two normalized nonnegative tables have the same row, column and XOR distributions. If each of their six cross-axis readouts differs by at most a nonnegative delta, their total variation is at most the smaller of 1 and nine eighths of delta. Fourier inversion expresses the table difference in the six remaining characters. The sum of absolute cell values is convex in the six differences. At the 64 corners of the unit cube its maximum is 36 before dividing by 32. The upper bound is attained at every delta. Both witnesses can have row, column and XOR weights (3, 2, 2, 2)/9. Two disjoint tables in this family have variation 1 and a gap of eight ninths in each cross-axis readout. Interpolation gives every smaller value.

**Theorem 1.2 (Sharp ambiguity for an exact three-readout cycle).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_exact_readout_sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_exact_readout_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the three cross-axis correlations from either directed cycle of Pauli axes. Two normalized tables agree on these correlations and share their row, column and XOR distributions. If the combined fourth-label marginal mass is at most eta, the greatest possible variation is the smaller of 1 and twice eta. At fixed marginals the variation is at most four times the smaller individual fourth-label marginal. Either side having zero fourth-label weight therefore forces the two tables to coincide. Each cycle leaves three Fourier coefficients. Their distinct axes make each row and column of the table difference a permutation of the fourth row. A single remaining character yields an attaining difference after scaling its positive and negative parts. Its combined fourth-label marginal mass is half the attained variation.

**Theorem 1.3 (A variation witness for any pair of exact readouts).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.two_exact_readouts_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.two_exact_readouts_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two selected cross-axis correlations there are tables agreeing on both and sharing row, column and XOR distributions, with fourth-label marginal mass at most eta and variation equal to the smaller of 1 and four times eta. Two unmeasured characters share an axis. Choosing their relative sign cancels the difference on one fourth-label slice and leaves a signed pair with the required variation. The witness uses combined fourth-label mass equal to a quarter of that variation.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_exact_readout_sharp`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.fixed_readout_sharp`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.two_exact_readouts_obstruction`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequal](PauliCouplingUnequal.md)
- Dependency: [D5/S3/TotalVariation/Metric](../../../TotalVariation/Metric.md)
