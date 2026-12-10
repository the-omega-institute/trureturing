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

**Theorem 1.4 (Exact cyclic-readout diameter at fixed distributions).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_exact_fixed_law_diameter`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_exact_fixed_law_diameter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix feasible row, column and XOR laws. Choose either directed cycle of Pauli axes and require the two tables to agree on its three cross-axis readouts. Their common readout values may vary when maximizing total variation. The maximum is four times the least of 24 probabilities, and some pair attains it. Take the four single-label probabilities in each of the three laws, then take the four joint binary probabilities for each of the three nonidentity labels k. In the cut for k, each axis is split into the pair {0, k} and its complement. If s, t and u are the respective masses outside that pair in the row, column and XOR laws, the four joint probabilities are (2 − s − t − u)/2, (s − t + u)/2, (−s + t + u)/2 and (s + t − u)/2.

For a difference of total variation T, its positive and negative parts each have mass T/4 in every row, column and XOR diagonal. Removing these parts from the two tables leaves a common nonnegative table whose single-label and binary cut masses have each dropped by T/4. Conversely, when all these residual masses are nonnegative, the three-cut feasibility theorem gives a common table after normalization. The zero-mass residual uses the zero table. Add the two signed parts of a suitably scaled unmeasured character to reach the claimed maximum.

For example, distribute 3/5 of the mass uniformly over the twelve entries outside one binary cut cell and 2/5 uniformly over all sixteen entries. Every single-label probability is at least 1/5, and the chosen cut cell has probability 1/10. The other cut cells have probabilities at least 1/10, so the maximum variation is 2/5.

**Theorem 1.5 (The coefficient of a table difference).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.coefficient_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.coefficient_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the two table coefficients to get the coefficient of the table difference. This lets equal readouts become zero constraints on a signed table.

**Theorem 1.6 (The nullspace of the prescribed cyclic measurements).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_readout_kernel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_readout_kernel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A signed table has zero row, column, XOR and selected cyclic coefficients exactly when it is constant on each of the four unmeasured-character blocks and the sum of those four constants is zero. This identifies every displacement in a fixed-record fiber.

**Theorem 1.7 (XOR addition on the four Pauli labels).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.xor_table`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.xor_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four-by-four lookup table agrees with bitwise XOR for every pair of labels. The signed cycle reconstruction uses this identity for the XOR sums of its cells.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.coefficient_sub`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_exact_fixed_law_diameter`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_exact_readout_sharp`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.cyclic_readout_kernel_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.fixed_readout_sharp`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.two_exact_readouts_obstruction`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.xor_table`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequalCuts](PauliCouplingUnequalCuts.md)
- Dependency: [D5/S3/TotalVariation/Metric](../../../TotalVariation/Metric.md)
