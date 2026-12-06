# The Hopf phase average and its Choi threshold

## Abstract

Uniform right-phase averaging induces a qubit depolarizing map, with a sharp complete-positivity threshold.

**Definition 1.1 (Uniform right-phase preparation).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PhaseAverageChannel.transportedMean`

*Formalization.* `D5/S3/Quantum/AURICOmega/HopfTransport/PhaseAverageChannel.transportedMean` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For unit quaternions L, R and q, average the fixed-axis Hopf readout of L q e^(it) R⁻¹ over t from 0 to 2π, with the measure dt/(2π).

**Definition 1.2 (The linear map in the frame before the output rotation).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PhaseAverageChannel.phaseAverageMap`

*Formalization.* `D5/S3/Quantum/AURICOmega/HopfTransport/PhaseAverageChannel.phaseAverageMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The depolarizing coefficient c is the i-coordinate of R⁻¹ i R. For every complex two-by-two matrix X, the map sends X to cX + (1-c) Tr(X) I/2.

**Theorem 1.3 (Pair averaging, Bloch action, and complete positivity).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PhaseAverageChannel.phase_average_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PhaseAverageChannel.phase_average_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full-turn mean is c L h(q) L⁻¹, where h(q) = q i q⁻¹. The transported outputs from q and qi have the same equal-weight mean and squared separation 4(1-c²). Before the left rotation, the mean matches the Bloch readout of the depolarizer on the input spinor projector, in the order (k, j, i). The matrix map preserves trace. The normalized Choi matrix has four nonzero Bell eigenvectors whose outer products sum to 2I. The eigenvalues are (1+3c)/4 and three copies of (1-c)/4, counting multiplicity. Complete positivity holds exactly for c at least -1/3.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PhaseAverageChannel.phaseAverageMap`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PhaseAverageChannel.phase_average_spec`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PhaseAverageChannel.transportedMean`
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionRayKernel](../QuaternionRayKernel.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../../Foundation/FiniteKrausRepresentation.md)
