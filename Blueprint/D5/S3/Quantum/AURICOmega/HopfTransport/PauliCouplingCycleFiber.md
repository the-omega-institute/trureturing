# The joint tables of one cyclic readout record

## Abstract

A fixed classical Pauli readout record determines the shape and diameter of the joint-table fiber.

**Theorem 1.1 (The simplex and sharp total variation diameter at a prescribed record).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber.cyclic_at_record_simplex_diameter`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber.cyclic_at_record_simplex_diameter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Prescribe both marginals, the XOR law and the three cross-axis readouts from one directed cycle. Take any nonnegative normalized table realizing the record. The three unmeasured characters divide its cells into four blocks of four. Subtract the minimum from each of the four entries in its block. The resulting residual table and the sum of the four minima are intrinsic to the record.

Each table with the same record is given by a unique nonnegative vector of four offsets with sum equal to the sum of minima. Add each offset to the corresponding block. This parametrizes a translated simplex, which is a single table when the sum is zero. The greatest total variation is four times the sum of minima, attained by putting the entire offset in two different blocks in the two tables.

The marginal, XOR and chosen readout constraints leave only the span of the three unmeasured Klein characters. Their joint sign patterns give the four blocks. A table difference is constant on every block and has zero total offset. Nonnegativity in each block then depends only on its least entry. Every offset is repeated four times, which gives the factor four in total variation.

**Theorem 1.2 (Compatibility and sharp diameter from the recorded values).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber.cyclic_record_compatibility`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber.cyclic_record_compatibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each of the row, column and XOR distributions has total mass one. Add their three contributions at a cell, divide by four and subtract one eighth. Add the three observed product characters weighted by their readings and divided by sixteen. The signed table then has the prescribed laws and readings. Its three unmeasured cross-axis character coefficients are zero.

Sum the smallest signed entry from each of the four hidden-character blocks. The record is compatible exactly when this sum is nonnegative. Every compatible table is normalized, and four times the sum is their attained total variation diameter.

Each table with the given measurements differs from the signed table by one constant per block, with the four constants adding to zero. To make the entries nonnegative, each constant must be at least the negative of its block minimum. The four inequalities admit such a zero-sum correction exactly when the block minima have nonnegative sum.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber.cyclic_at_record_simplex_diameter`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber.cyclic_record_compatibility`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration](PauliCouplingReadoutCalibration.md)
