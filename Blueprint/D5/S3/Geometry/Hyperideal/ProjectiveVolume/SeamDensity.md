# Projective seam Jacobian and scalar density transport

## Abstract

Projective seam Jacobian and scalar density transport

**Theorem 1.1 (The explicit fractional-linear Jacobian is the actual Frechet derivative).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.fderiv_eq_jacobian`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.fderiv_eq_jacobian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the nonzero-denominator chart the map is differentiable. The quotient rule on every affine line determines the action of its Frechet derivative on every tangent vector.

**Theorem 1.2 (The oriented seam Jacobian has the fourth-power projective denominator).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.jacobian_det`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.jacobian_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both affine ray-and-tangent bases have determinant minus one. In these bases the linear lift is block triangular. Its ray factor and the three tangent normalization factors supply the exact fourth power.

**Theorem 1.3 (Positive projective denominator and normalization energy give equality of normalized rays).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.normalized_point`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.normalized_point` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive normalization energy and positive denominator, the normalized projective target ray equals the linear image of the normalized source ray.

**Theorem 1.4 (The absolute Jacobian cancels the change in the scalar density formula).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.density_pullback`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.density_pullback` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity uses a nonsingular lift and nonzero projective denominator and normalization energy. The Gram determinant gives the absolute linear determinant and the squared inverse energy gives the fourth power. A hyperbolic volume interpretation requires a Lorentzian form of signature (3,1) and charts on the chosen time sheet.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.density_pullback`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.fderiv_eq_jacobian`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.jacobian_det`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.normalized_point`
