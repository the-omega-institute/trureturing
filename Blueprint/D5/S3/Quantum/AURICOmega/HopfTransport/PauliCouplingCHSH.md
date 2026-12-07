# The sharp minimum spin CHSH score with fixed Pauli marginals

## Abstract

A single Pauli coupling attains the smallest squared spin CHSH score.

**Theorem 1.1 (Sharp minimum over the joint law).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSH.optimal_spin_chsh_squared`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSH.optimal_spin_chsh_squared` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the left and right Pauli label marginals. For a nontrivial character, write x and y for its marginal expectations and let A be max(0, |x| + |y| − 1). Over all feasible XOR laws, the smallest squared score is four times the largest sum of two of the squared A values, and a single joint table attains it. The three-cut criterion supplies a joint table for the clipped character vector. Each clipped coordinate has the smallest possible absolute value. This lets one simultaneous witness minimize the largest two-axis sum. In the prepared-singlet Pauli model this is the square of the smallest optimized CHSH value for nondegenerate spin measurements.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSH.optimal_spin_chsh_squared`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequalCuts](PauliCouplingUnequalCuts.md)
