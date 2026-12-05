# Rotation lifts and payload parity

## Abstract

A rational rotation of the two-sheet output plane lifts to one rational orthogonal matrix exactly at even payload dimension or when 2(1+c) is a rational square.

For k payload coordinates on each sheet, the normalized output at (z,x) is (I + B(z,x) tensor I) / (2k), where B(z,x) has diagonal (z,-z) and off-diagonal x. The rotation with first column (c,s), c^2+s^2 = 1, lifts when one rational orthogonal matrix conjugates the output at every (z,x) to the output at the rotated point.

**Theorem 1.1 (Which rotations lift).**

Lean statement: `D5/S3/Quantum/AURICOmega/OutputPlane/Klein64PayloadRotationLift.liftsRotation_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OutputPlane/Klein64PayloadRotationLift.liftsRotation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rotation lifts exactly when k is even or 2(1+c) is a rational square. The half-angle matrix S = (1+c)I + sJ, with J the sheet quarter turn, intertwines B with its rotation and has Gram matrix 2(1+c)I. At even k a rational payload matrix with Gram matrix the inverse scalar exists blockwise, and S tensor it is orthogonal; a square scalar gives the same directly, and the half turn is J tensor I. At odd k the blocks of an intertwiner commute with B and form a matrix over the quadratic algebra Q[X]/(X^2 - t); its determinant squares to an odd power of the Gram scalar, which leaves a rational square.

**Theorem 1.2 (Similarity of a single pair of outputs).**

Lean statement: `D5/S3/Quantum/AURICOmega/OutputPlane/Klein64PayloadRotationLift.sheetOutput_similar_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OutputPlane/Klein64PayloadRotationLift.sheetOutput_similar_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive k, outputs at (z,x) and (u,y) are rationally orthogonally similar exactly when u^2+y^2 = z^2+x^2 = t and k is even, or d = 2(1+(zu+xy)/t) or d/t is a rational square. The second family uses S times B, so at odd k a single pair can be similar although the rotation carrying it does not lift: (1,1) and (-1,1) have d = 2 and d/t = 1.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OutputPlane/Klein64PayloadRotationLift.liftsRotation_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OutputPlane/Klein64PayloadRotationLift.sheetOutput_similar_iff`
