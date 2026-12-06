# Complete positivity for radial scaling with axial skew

## Abstract

A radial Bloch map with an axial skew has a sharp complete-positivity threshold.

**Definition 1.1 (Axial-skew qubit map).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/SkewPhaseChannel.skewMap`

*Formalization.* `D5/S3/Quantum/AURICOmega/HopfTransport/SkewPhaseChannel.skewMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the qubit map whose unnormalized Choi matrix has corner diagonal (1+c)/2, corner off-diagonal c−wi and its conjugate, and two remaining diagonal values (1−c)/2.

**Theorem 1.2 (Sharp complete positivity, trace preservation and Bloch action).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/SkewPhaseChannel.skewMap_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/SkewPhaseChannel.skewMap_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real c and w the map preserves trace and acts on the existing Bloch coordinates by (x,y,z) ↦ (cx−wy,wx+cy,cz). It is completely positive exactly when −1/3 ≤ c ≤ 1 and 4w² ≤ (1−c)(1+3c). The two middle coordinates give the upper bound c ≤ 1. In the corner block the two eigenvalues are (1+c)/2 ± √(c²+w²). The corner lower eigenvalue determines the quadratic boundary.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/SkewPhaseChannel.skewMap`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/SkewPhaseChannel.skewMap_spec`
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../../Foundation/FiniteKrausRepresentation.md)
- Dependency: [D5/S3/Quantum/Information/ActualPureQubitGeometry](../../Information/ActualPureQubitGeometry.md)
- Dependency: [D5/S3/QuantumChannels/DalySuperchannelMinimalExtension](../../../QuantumChannels/DalySuperchannelMinimalExtension.md)
