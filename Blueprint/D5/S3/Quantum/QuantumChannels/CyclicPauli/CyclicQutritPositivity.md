# Signed cyclic qutrit amplification

## Abstract

The calibrated cyclic Pauli map has a closed signed positivity interval with a qutrit reference.

**Theorem 1.1 (The exact signed positivity interval).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritPositivity.cyclic_qutrit_amplification_signed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritPositivity.cyclic_qutrit_amplification_signed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the orientation fixed to true, qutrit amplification preserves every positive semidefinite input exactly for scales from (√2 − 2)/4 through (7 − √33)/8, inclusive. The sign of the scale selects the corresponding ray cutoff. At each endpoint a Frobenius-unit test of rank exactly three has zero normalized Choi pairing.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritPositivity.cyclic_qutrit_amplification_signed_iff`
- Dependency: [D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQutritPositivity](CyclicNegativeQutritPositivity.md)
- Dependency: [D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicPositiveQutritPositivity](CyclicPositiveQutritPositivity.md)
