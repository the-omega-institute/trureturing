# The sharp Bell calibration gap at singlet input

## Abstract

For a fixed singlet input, the observed Bell XOR mass can exceed the exact bound from two classical Pauli marginals.

**Theorem 1.1 (A universal bound and an attaining channel).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSharpSingletGap.sharp_singlet_matching_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSharpSingletGap.sharp_singlet_matching_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use one two-qubit completely positive trace-preserving map for signed local Pauli tomography and a Bell trial prepared in the singlet. For each nonidentity target, subtract the pointwise overlap of the resulting local marginals after shifting the right label by that target.

Every such map has excess at most three times one plus the square root of 129, divided by 64. For each target a channel with four Kraus operators attains this value. The proof reindexes the same channel between the operational matrix conventions and the Bell-sector proof.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSharpSingletGap.sharp_singlet_matching_gap`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliBellKrausSectors](PauliBellKrausSectors.md)
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell](PauliCouplingUniformBell.md)
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliMatchingKrausUpper](PauliMatchingKrausUpper.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../../Foundation/FiniteKrausRepresentation.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteStateChannelReindex](../../Foundation/FiniteStateChannelReindex.md)
