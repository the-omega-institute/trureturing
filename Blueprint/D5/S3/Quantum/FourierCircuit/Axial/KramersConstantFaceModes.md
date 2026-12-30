# Actual constant Fourier component mode squares

## Abstract

KramersConstantFaceModes

**Theorem 1.1 (Literal constant flat component supplies the directed mode-square identity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersConstantFaceModes.constant_flat_mode_square`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersConstantFaceModes.constant_flat_mode_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Using the actual protected constant-flat phase-root theorem, all finite normalized cubic phase choices are classified, with the three linear character cases excluded by cyclic closure. The two actual protected directedCubeCoefficient values then have one zero mode and one unit-scaled mode. Restoring the literal squared mass proves that the squared difference of their mode masses equals its fourth power. Zero support is treated separately.

**Theorem 1.2 (Actual complementary rows supply both pure-face mode gates).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersConstantFaceModes.constant_complementary_mode_squares`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersConstantFaceModes.constant_complementary_mode_squares` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The second literal component row inherits constant squared mass by complementary unit normalization, so both directed mode-square identities follow from the actual cyclic equations. These are the precise constant-mode premises used by the quartet dependence dichotomy; the geometric anchor transport and pure-complex classification remain separately written.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersConstantFaceModes.constant_complementary_mode_squares`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersConstantFaceModes.constant_flat_mode_square`
- Dependency: [D5/S3/Quantum/FourierCircuit/Axial/KramersTwoChirpInterference](KramersTwoChirpInterference.md)
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersTripleVandermonde](../KramersTripleVandermonde.md)
