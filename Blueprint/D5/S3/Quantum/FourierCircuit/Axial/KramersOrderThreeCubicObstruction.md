# High axial increment obstruction from the real cubic discriminant

## Abstract

KramersOrderThreeCubicObstruction

**Definition 1.1 (Literal imaginary-coordinate Gram entry).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersOrderThreeCubicObstruction.incrementImagDot`

*Formalization.* `D5/S3/Quantum/FourierCircuit/Axial/KramersOrderThreeCubicObstruction.incrementImagDot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The axial imaginary coordinate of the first complex component and the real and imaginary transverse coordinates of the second form the actual three-component dot product.

**Definition 1.2 (Actual oriented imaginary-coordinate determinant).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersOrderThreeCubicObstruction.incrementImagDet`

*Formalization.* `D5/S3/Quantum/FourierCircuit/Axial/KramersOrderThreeCubicObstruction.incrementImagDet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The signed determinant of the three literal imaginary coordinate columns detects the nondegenerate increment chart.

**Theorem 1.3 (High nondegenerate axial autocorrelations are incompatible).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersOrderThreeCubicObstruction.no_high_nondegenerate_autocorrelation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersOrderThreeCubicObstruction.no_high_nondegenerate_autocorrelation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both imported directed complex cyclic autocorrelations cannot vanish with the displayed six unit-product imaginary Gram entries, nonzero actual imaginary determinant, and real-component sum above three halves. The proof derives the real and imaginary moment equations, cofactor norm and affine-axis elimination, and contradicts the nonnegative discriminant of the three actual real components. Derivation of the Gram hypotheses from a quaternionic order-three family rotation, the singular branch and the global symmetry reduction are separate written mathematics; this theorem is precisely the nondegenerate finite component obstruction.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersOrderThreeCubicObstruction.incrementImagDet`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersOrderThreeCubicObstruction.incrementImagDot`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersOrderThreeCubicObstruction.no_high_nondegenerate_autocorrelation`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation](../KramersCommonPhaseAutocorrelation.md)
