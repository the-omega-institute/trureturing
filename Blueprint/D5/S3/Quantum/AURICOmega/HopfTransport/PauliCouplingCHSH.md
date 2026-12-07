# The sharp minimum spin CHSH score with fixed Pauli marginals

## Abstract

A single Pauli coupling attains the smallest squared spin CHSH score.

**Theorem 1.1 (Sharp minimum over the joint law).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSH.optimal_spin_chsh_squared`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSH.optimal_spin_chsh_squared` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ryszard Horodecki, Paweł Horodecki, Michał Horodecki (1995). *Violating Bell inequality by mixed spin-1/2 states - necessary and sufficient condition*. DOI: [10.1016/0375-9601(95)00214-N](https://doi.org/10.1016/0375-9601(95)00214-N). URL: <https://www.sciencedirect.com/science/article/pii/037596019500214N>.

*Commentary.*

Fix the left and right Pauli label marginals. For a nontrivial character, write x and y for its marginal expectations and let A be max(0, |x| + |y| − 1). Over all feasible XOR laws, the smallest squared score is four times the largest sum of two of the squared A values. One joint table attains that score and the absolute value A on each of the three axes. The three-cut criterion supplies a joint table for the clipped character vector. Each clipped coordinate has the smallest possible absolute value. This lets one simultaneous witness minimize the largest two-axis sum. In the prepared-singlet Pauli model the joint label law is independent of the measurement settings. For each such law the Horodecki criterion gives the optimized nondegenerate spin CHSH score. Squaring this optimized value gives the score minimized here.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSH.optimal_spin_chsh_squared`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUnequalCuts](PauliCouplingUnequalCuts.md)
