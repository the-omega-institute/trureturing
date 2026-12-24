# Paired angular readings with bounded drift

## Abstract

Common rotation and unequal side rotations give an attained angular separation threshold.

**Theorem 1.1 (The exact separation of the two angular pairs).**

$$\operatorname{max}\left(0, \frac{\operatorname{abs}\left(g\right)}{2}+\operatorname{max}\left(0, \operatorname{abs}\left(m\right)-2nu\right)-2r\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/FoldedAngleDrift.commonOffset_sideError_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let m be the center displacement and g the difference of the two side displacements. A common shift d has absolute value at most twice the common offset budget ν. The signed errors e₁ and e₂ have absolute value at most twice the side budget r. Take both budgets nonnegative. The attainable discrepancies are the larger of the magnitudes of m+d+g/2+e₁ and m+d−g/2+e₂ for these admissible shifts.

Before applying the side shifts the larger magnitude is |m+d|+|g|/2. A common shift toward zero reduces |m+d| to max(0,|m|−2ν). Each side shift can reduce its own magnitude by up to 2r. Clipping each of these shifts to its permitted interval attains the stated least value.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/FoldedAngleDrift.commonOffset_sideError_minimum`
