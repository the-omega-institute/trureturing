# Full-turn target ball from shared-length stiffness

## Abstract

Full-turn target ball from shared-length stiffness

**Theorem 1.1 (Radial stiffness supplies a full ball of curvature targets).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.target_in_gradient_range`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.target_in_gradient_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Minimize the shifted co-volume on a compact length ball. At a boundary minimizer the inward directional derivative is nonnegative, but the certified radial stiffness dominates the target perturbation and forces this derivative to be negative. The remaining interior minimizer has the requested gradient.

**Theorem 1.2 (Strong monotonicity controls the length reconstruction error).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.inverse_gradient_lipschitz`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.inverse_gradient_lipschitz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integrating a uniform Hessian lower bound along a straight length segment gives the strong monotonicity hypothesis. The Lean implication then gives uniqueness and an inverse Lipschitz estimate on the certified domain.

**Theorem 1.3 (The Schur step preserves nonnegative quadratic forms).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.positive_pivot_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.positive_pivot_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational interval program uses this completion of squares for each successive positive pivot. The program itself and its geometric interpretation are separate replay and written evidence, not Lean-checked applications.

**Theorem 1.4 (Exact margins for the fixed physical carrier).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.target_box_margins`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.target_box_margins` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the fixed 160-cell carrier the outward interval LDL replay supplies stiffness 4394/1024 throughout the cosh cube of radius 1/2400. Using the separately certified full-turn root, the length ball of radius 1/3850 is inside that cube. The 25 independent target angles may each vary by at most 1/4500 radians. This is a fixed-carrier result; general CFMP is not claimed.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.inverse_gradient_lipschitz`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.positive_pivot_shift`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.target_box_margins`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPHessianTargetBall.target_in_gradient_range`
