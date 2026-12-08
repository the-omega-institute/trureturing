# Sharp tolerance at nonuniform calibration

## Abstract

The least common tolerance for a cyclic Pauli record with fixed feasible calibration laws.

**Theorem 1.1 (The attained single and paired inequality threshold).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingNonuniformTolerance.sharp_nonuniform_cyclic_tolerance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingNonuniformTolerance.sharp_nonuniform_cyclic_tolerance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the two marginal laws and the XOR law, and suppose that some common nonnegative Pauli table realizes them. In either cycle, take the signed table at the measured means. An inequality chooses a cell from each of its four blocks. Its offset is sixteen times the sum of the chosen signed entries, and its normal is the sum of their sign triples.

The least tolerance is the maximum of zero and the certificate ratios. For a single inequality or an equal average of two whose combined normal lies on a coordinate axis, divide the negated offset by the sum of the absolute normal coordinates. A zero normal contributes zero. At the resulting tolerance an actual common table realizes a corrected record.

Finite box duality reduces feasibility to row-stochastic cell weights. On each sign region a linear objective has an extreme minimizer. With two active sign constraints, the four column masses are 1 plus or minus one common parameter. Hall matching after half-integer rounding gives two supported selections whose average preserves the active constraints. Support and the active constraints determine an extreme point. The other nonzero normals admit a single selection.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingNonuniformTolerance.sharp_nonuniform_cyclic_tolerance`
- Dependency: [D5/S3/Analytic/Convexity/FiniteBoxFeasibility](../../../Analytic/Convexity/FiniteBoxFeasibility.md)
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber](PauliCouplingCycleFiber.md)
