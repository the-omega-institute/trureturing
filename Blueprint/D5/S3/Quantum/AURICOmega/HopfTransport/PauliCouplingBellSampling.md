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

In each direction, the observed pair using the two other nonidentity axes has signed readout zero. For every table with the measured local laws, the coefficient for that pair is twice the table's zero-XOR mass minus one.

A table matching the full sampled Bell law has zero-XOR mass q(0). Since q(0) differs from one half, its coefficient for that pair is nonzero, contradicting the measured signed readout.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBellSampling.uniform_bell_sampling_cycle_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBiasedBell](PauliCouplingBiasedBell.md)
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell](PauliCouplingUniformBell.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteStateChannelReindex](../../Foundation/FiniteStateChannelReindex.md)
