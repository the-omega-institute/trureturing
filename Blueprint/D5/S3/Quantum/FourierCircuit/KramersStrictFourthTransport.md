# Strict sparse fourth-packet coefficient transport obstruction

## Abstract

Opposite cubic rotations obstruct negative oriented-area transport in the actual strict fourth frame

**Theorem 1.1 (Actual fourth-frame column orthogonality reverses the two triangle areas).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersStrictFourthTransport.actual_fourth_row_area_flip`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersStrictFourthTransport.actual_fourth_row_area_flip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal complex column orthogonality of the sparse fourth frame gives the opposite signs of the imaginary products of the two actual row-pair triangles. This is the exact area identity used to derive the real coefficient determinant minus two.

**Theorem 1.2 (Two opposite cubic coefficient rotations contradict determinant minus two).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersStrictFourthTransport.no_strict_fourth_oriented_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersStrictFourthTransport.no_strict_fourth_oriented_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the literal normalized real coefficient transport with two opposite cubic rotations, left multiplication by the adjugate and the exact negative determinant give two incompatible scalar equations. The real unit circle transport factors cannot both exist: the matrix entry forced to zero makes its determinant a nonnegative square. The actual row-triangle area identity above supplies the determinant sign; the full passage from the sparse physical frame to these coefficient coordinates remains written mathematics. Jointly with the independently treated degenerate endpoint it excludes the dependent-plane chart, not unrestricted Kramers or dimension-six MUB nonexistence.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersStrictFourthTransport.actual_fourth_row_area_flip`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersStrictFourthTransport.no_strict_fourth_oriented_transport`
