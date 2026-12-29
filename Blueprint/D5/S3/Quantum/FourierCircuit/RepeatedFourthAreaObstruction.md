# Actual fourth-frame row area transfer contradicts horizontal relative phases

## Abstract

RepeatedFourthAreaObstruction

**Theorem 1.1 (Literal real row transfer has oriented determinant two).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RepeatedFourthAreaObstruction.actual_transfer_det_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RepeatedFourthAreaObstruction.actual_transfer_det_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two actual real transfer row equations at the complex basis inputs 1 and i, together with the off-diagonal real-frame identity and nonzero oriented minor, imply the determinant ratio exactly two. The determinant of the real-linear complex map is the difference of squared norms of its linear and antilinear coefficients.

**Theorem 1.2 (Three horizontal relative products contradict determinant-two rotated transfer).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RepeatedFourthAreaObstruction.rotated_horizontal_transfer_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RepeatedFourthAreaObstruction.rotated_horizontal_transfer_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact unit rotation phases have mutual real overlap minus one half. The determinant-two transfer and vanishing vertical component of the relative products force all three nonzero complex preimages pairwise real orthogonal, which is impossible by their literal cyclic product.

**Theorem 1.3 (Combined actual finite row and horizontal gates are inconsistent).**

Lean statement: `D5/S3/Quantum/FourierCircuit/RepeatedFourthAreaObstruction.repeated_full_fourth_area_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/RepeatedFourthAreaObstruction.repeated_full_fourth_area_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The preceding two theorems compose to exclude the exact finite gates furnished by the normalized quaternion fourth-frame chart. Full quaternion row unitarity yielding the real orthonormal frame, horizontal phase gauge, transfer equation, and the physical exclusion of the boundary remain separate written geometry; this native result is the finite mathematical core, not an unrestricted MUB theorem.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/RepeatedFourthAreaObstruction.actual_transfer_det_two`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RepeatedFourthAreaObstruction.repeated_full_fourth_area_impossible`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/RepeatedFourthAreaObstruction.rotated_horizontal_transfer_impossible`
