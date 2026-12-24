# Positive-ray cyclic qutrit floor

## Abstract

The positive ray has a sharp rank-three normalized Choi floor in the calibrated orientation.

**Theorem 1.1 (The sharp pairing bound on the positive ray).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicPositiveQutritPositivity.positive_normalizedChoi_rank_three_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicPositiveQutritPositivity.positive_normalizedChoi_rank_three_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At scale u ≥ 0 in orientation true, the normalized Choi pairing of a test of rank at most three is bounded below by its squared Frobenius norm times (1 − 4uα)/16, where α = (7 + √33)/8. Compressing to the right support gives the bound, and a Frobenius-unit test of rank exactly three attains it.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicPositiveQutritPositivity.positive_normalizedChoi_rank_three_floor`
- Dependency: [D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQubitPositivity](CyclicQubitPositivity.md)
