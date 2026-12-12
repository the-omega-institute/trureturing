# Nearest physical cell distribution

## Abstract

Nearest physical cell distribution.

**Theorem 1.1 (The attained spectral optimum).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum.hellinger_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum.hellinger_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A probability law on the ordered slots gives a real symmetric array of averaged square roots. Varying the phases on its off-diagonal pairs gives Hermitian matrices. The minimum squared Hellinger distance is one minus the maximum Frobenius norm of their positive spectral parts. A trace-one positive matrix realizes the minimum.

**Theorem 1.2 (Positive scaling preserves the physical readout).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum.physical_readout_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum.physical_readout_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive scaling multiplies both every squared entry modulus and the purity of a positive semidefinite matrix by the square of the scale. The resulting normalized readout is the same.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum.hellinger_minimum`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum.physical_readout_scale`
- Dependency: [D5/S3/Quantum/GNSMatrix](../../../GNSMatrix.md)
- Dependency: [D5/S3/Quantum/Matrix/CartesianVariance](../../../Matrix/CartesianVariance.md)
- Dependency: [D5/S3/Zeros/GRH/Lib/General/LinearAlgebra/FramedCoefficient](../../../../Zeros/GRH/Lib/General/LinearAlgebra/FramedCoefficient.md)
