# Negative-ray cyclic qutrit floor

## Abstract

The negative ray has a sharp rank-three normalized Choi floor in either calibrated orientation.

**Theorem 1.1 (The sharp pairing bound on the negative ray).**

Lean statement: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQutritPositivity.negative_normalizedChoi_rank_three_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQutritPositivity.negative_normalizedChoi_rank_three_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At scale −u with u ≥ 0, the normalized Choi pairing of a test of rank at most three is bounded below by its squared Frobenius norm times (1 − 4uα)/16, where α = 1 + √2/2. A test supported on the singlet, a circular triplet line and the remaining triplet axis achieves the bound after unitary transport and Frobenius normalization. The resulting test has rank exactly three.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQutritPositivity.negative_normalizedChoi_rank_three_floor`
- Dependency: [D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel](CyclicChoiModel.md)
