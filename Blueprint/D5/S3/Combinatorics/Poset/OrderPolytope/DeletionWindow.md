# Log-concavity of the transformed window mass

## Abstract

Logarithmic coordinates give a log-concave deletion-window mass.

**Theorem 1.1 (Log-concavity of the transformed window mass).**

Lean statement: `D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindow.transformedMass_rpow_mul_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindow.transformedMass_rpow_mul_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At logarithmic threshold s, use log(zₚ) + s for a predecessor coordinate zₚ and −log(1 − z_q) − s for a successor coordinate z_q. Coordinates incomparable with the mark are unchanged. The window constraints form convex sections and the Jacobian of the inverse transformation is the exponential of an affine function. The finite-dimensional Prékopa–Leindler inequality gives the multiplicative concavity bound for section mass.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/OrderPolytope/DeletionWindow.transformedMass_rpow_mul_le`
- Dependency: [D5/S3/Arith/AbsoluteValues/Heights/PrekopaLeindler](../../../Arith/AbsoluteValues/Heights/PrekopaLeindler.md)
