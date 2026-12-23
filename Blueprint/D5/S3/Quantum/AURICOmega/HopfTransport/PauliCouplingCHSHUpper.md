# The sharp maximum spin CHSH score with fixed Pauli marginals

## Abstract

Twelve projected interval edges determine the greatest squared spin CHSH score.

**Theorem 1.1 (Sharp maximum over the joint law).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSHUpper.maximal_spin_chsh_squared`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSHUpper.maximal_spin_chsh_squared` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ryszard Horodecki, Paweł Horodecki, Michał Horodecki (1995). *Violating Bell inequality by mixed spin-1/2 states - necessary and sufficient condition*. DOI: [10.1016/0375-9601(95)00214-N](https://doi.org/10.1016/0375-9601(95)00214-N). URL: <https://www.sciencedirect.com/science/article/pii/037596019500214N>.

*Commentary.*

Fix the two Pauli label marginals. For a character, write x and y for its marginal expectations. The output expectation lies between |x+y|−1 and 1−|x−y|. For each pair of axes, these two intervals and the other axis interval give an exact two-dimensional projection of the Bell character tetrahedron. The squared radius reaches a maximum on one of the four coordinate edges of the projection. On that edge the greater squared endpoint of the other coordinate determines the score. Compare all three projections and multiply by four. The resulting bound is attained by one joint table. In the prepared-singlet Pauli model both sides use the same Pauli label axes, and the joint label law is independent of measurement settings. The Horodecki criterion identifies the resulting score with the square of CHSH optimized over nondegenerate spin measurements.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSHUpper.maximal_spin_chsh_squared`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSH](PauliCouplingCHSH.md)
