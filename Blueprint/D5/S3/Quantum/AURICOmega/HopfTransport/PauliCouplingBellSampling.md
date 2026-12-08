# Uniform Bell sampling and the two directed Pauli cycles

## Abstract

A biased Bell sampler can prevent one fixed channel from admitting a shared Pauli table.

**Theorem 1.1 (Uniform Bell sampling is necessary and sufficient).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBellSampling.uniform_bell_sampling_cycle_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBellSampling.uniform_bell_sampling_cycle_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consider a normalized law on the four Bell input labels relative to the singlet. Uniformity is equivalent to a guarantee that holds for every two-qubit channel and each directed Pauli cycle. For every such channel and cycle, there exists a nonnegative table matching the two local laws, the Bell input-output XOR law, and all three signed readouts.

For a nonuniform law, choose a nonidentity axis t for which the Bell half-pair {I,t} has mass different from one half. The fixed channel averages two same-axis product rotations with simultaneous angle reversal. Both local laws are uniform on {I,t}, and the Bell zero-difference mass q(0) equals the input mass of that half-pair.

In each direction, the observed pair using the two other nonidentity axes has signed readout zero. Every table with those local laws and that Bell marginal would force the same coefficient to be twice q(0) minus one.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBellSampling.uniform_bell_sampling_cycle_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBiasedBell](PauliCouplingBiasedBell.md)
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell](PauliCouplingUniformBell.md)
