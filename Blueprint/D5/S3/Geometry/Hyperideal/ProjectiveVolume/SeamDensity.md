# Projective seam Jacobian and physical volume density

## Abstract

Projective seam Jacobian and physical volume density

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

**Theorem 1.3 (A positive projective denominator preserves the actual normalized timelike point).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.normalized_point`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.normalized_point` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The pulled-back Gram form gives exactly the normalized point in the source coordinates, transported by the original linear lift. The positive denominator keeps the time sheet rather than identifying the opposite hyperboloid ray.

**Theorem 1.4 (The absolute Jacobian cancels the exact change in projective volume density).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.density_pullback`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.density_pullback` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The determinant of the congruent Gram form contributes the absolute linear determinant and the squared inverse timelike norm contributes the fourth power. The pointwise equality includes either orientation. A global change of variables, atlas assembly and Schlaefli hinge flux are not assumed or established here.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.density_pullback`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.fderiv_eq_jacobian`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.jacobian_det`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity.normalized_point`
