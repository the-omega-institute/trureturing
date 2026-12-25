# Kramers three-dependency normalizer obstruction

## Abstract

Three distinct rooted dependencies are obstructed in the two literal quaternionic normalizer branches.

**Theorem 1.1 (No pure-imaginary normalizer transverse configuration).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersTripleDependencyObstruction.no_pure_imaginary_normalizer`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersTripleDependencyObstruction.no_pure_imaginary_normalizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual three complex transverse overlaps have the stipulated quaternionic-MU-forced values and their literal norms. The overlap cocycle and norms give five polynomial equalities. An explicit integer polynomial combination is the nonzero constant 112404, proving contradiction with ordinary exact arithmetic.

**Theorem 1.2 (No three aligned dependencies in the complex-circle normalizer).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersTripleDependencyObstruction.no_three_aligned_complex_circle`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersTripleDependencyObstruction.no_three_aligned_complex_circle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal transverse overlap identities and two physical mixed-slot energy tests on each actual external edge determine two polynomial constraints in the axial coordinates and the rational half-angle phase. Cyclic elimination and positivity force the phase to be cubic. The nonzero transverse masses then force all three actual transverse vectors to agree, contradicting the required conjugated phase transport on the remaining edge. The complete physical reduction from common Kramers bases to these normalizer coordinates remains separately written; this endpoint is the exact conditional coordinate obstruction, not unrestricted MUB nonexistence.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersTripleDependencyObstruction.no_pure_imaginary_normalizer`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersTripleDependencyObstruction.no_three_aligned_complex_circle`
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionComparisonModel](../AURICOmega/QuaternionComparisonModel.md)
