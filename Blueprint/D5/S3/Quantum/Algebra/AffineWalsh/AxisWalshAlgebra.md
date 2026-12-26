# The one-axis affine image is the full Walsh lower block algebra

## Abstract

The single-axis affine action in Walsh coordinates over a field of characteristic zero.

**Theorem 1.1 (The one-axis affine image is the full Walsh lower block algebra).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisWalshAlgebra.axisForwardWalshImage_iff_lowerBlock`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisWalshAlgebra.axisForwardWalshImage_iff_lowerBlock` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Walsh conjugate of every forward affine generator has zero entries in the constant output row for all nonconstant inputs. This condition is closed under algebra operations. The established one-axis matrix-unit proof supplies all remaining positions, and scalar extension keeps each of those matrix units in the image. Thus the only constrained block is the constant output row on nonconstant inputs.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisWalshAlgebra.axisForwardWalshImage_iff_lowerBlock`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/RationalExtension](RationalExtension.md)
