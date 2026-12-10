# Sharp cyclic Pauli sign-pattern mass

## Abstract

Fixed Pauli calibration gives an attained upper bound for each cyclic sign pattern.

**Theorem 1.1 (The largest mass of a prescribed sign pattern).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingPatternMass.sharp_pattern_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingPatternMass.sharp_pattern_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix row, column and XOR laws realized by a normalized nonnegative joint table. Choose either directed cycle and one observed sign pattern. Each of its four cells is bounded by its row, column and XOR atom masses and its masses in the three binary Klein cut cells. The maximum pattern mass equals the sum of the four cellwise minima and is attained.

The four pattern cells meet each atom and each binary cut cell exactly once. Subtracting their minima leaves nonnegative atom and cut masses. The cut feasibility theorem realizes the residual laws, including the zero-mass case, and adding back the subtracted masses attains the bound.

For every table with these laws, four times the pattern mass equals one plus the dot product of the chosen signs with the three cyclic means. This identity turns the mass bound into an inequality on the readouts.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingPatternMass.sharp_pattern_mass`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber](PauliCouplingCycleFiber.md)
