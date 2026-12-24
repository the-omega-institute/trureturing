# A rational quarter-turn completes the affine operator algebra

## Abstract

A single rational quarter-turn completes the affine operator algebra on the three-axis cell.

**Theorem 1.1 (The affine algebra is proper and one orthogonal generator suffices).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/RationalExtension.rational_quarter_turn_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/RationalExtension.rational_quarter_turn_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the rational state space on the threefold product of the four-element field in the digit order 0, 1, u, 1+u, where u²=u+1. Each coordinatewise affine operator sends the computational basis vector at x to the basis vector at a·x+b. These operators generate a proper unital rational algebra.

Choose any Walsh vector whose three factors are nonconstant. The quarter-turn sends this vector to the constant vector and sends the constant vector to the negative of the chosen vector. It fixes all other Walsh vectors. Its matrix in computational coordinates has rational entries, is orthogonal, and has determinant one. Adjoining it generates all rational endomorphisms.

Signed translation averages give the one-axis Walsh projections. Multipliers connect nonconstant coordinates, and a reset supplies the matrix units from the constant coordinate. Tensor products give the units with input support contained in output support. That condition also holds under multiplication and excludes the unit from the chosen full-support coordinate to the constant one. Projecting the quarter-turn at both ends gives precisely that unit. Composing it with the old units then gives every matrix unit.

A written support argument gives the converse for this choice of turn. If the chosen vector has a constant factor on an axis, the signed swap acts only on Walsh coordinates with zero support on that axis. The subspace spanned by vectors with nonzero support on that axis is fixed by the swap and preserved by all original generators. The enlarged algebra preserves this proper nonzero subspace.

The generation statement uses rational linear combinations and matrix products in the fixed representation.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/RationalExtension.rational_quarter_turn_extension`
