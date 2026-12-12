# The equal-radius limit of attained Bloch secant maxima

## Abstract

The attained mixed-radius secant maximum tends to an ambient derivative maximum.

**Theorem 1.1 (The common sphere and ball derivative maximum).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBlochMixedRadiusAttainedLimit.aligned_mixed_radius_attained_left_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBlochMixedRadiusAttainedLimit.aligned_mixed_radius_attained_left_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix an aligned Bloch filter and an outer radius in (0,1]. Let the inner radius approach the outer radius from below. The attained mixed-radius secant maximum tends to the maximum operator norm of the ambient derivative on the outer sphere. The same value is the maximum on the closed ball.

The upper bound follows from the derivative estimate on the ball. For the lower bound, tilt a near-maximizing derivative direction strictly inward so that the short secants stay inside and reach the nearby inner spheres.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBlochMixedRadiusAttainedLimit.aligned_mixed_radius_attained_left_limit`
- Dependency: [D5/S3/Geometry/Lorentz/QuaternionBlochMixedRadius](QuaternionBlochMixedRadius.md)
