# Log-concavity of the transformed window mass

## Abstract

Logarithmic coordinates give a log-concave deletion-window mass.

**Theorem 1.1 (Log-concavity of the transformed window mass).**

Lean statement: `D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindow.transformedMass_rpow_mul_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindow.transformedMass_rpow_mul_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use negative logarithms of one minus predecessor coordinates and of successor coordinates. In these coordinates the window constraints form convex sections and the Jacobian is exponential affine. The finite-dimensional Prékopa–Leindler inequality gives the multiplicative concavity bound for section mass.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindow.transformedMass_rpow_mul_le`
- Dependency: [D5/S3/Arith/AbsoluteValues/Heights/PrekopaLeindler](../../../Arith/AbsoluteValues/Heights/PrekopaLeindler.md)
