# Attainment on distinct Bloch spheres

## Abstract

An ordered normalized Bloch filter admits a meridian formula for its largest mixed-radius secant.

**Theorem 1.1 (Attained secant maximum on a signed meridian).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBlochMixedRadius.aligned_mixed_radius_secant`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBlochMixedRadius.aligned_mixed_radius_secant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix orthogonal unit vectors e and j, filter coefficients a and b in [0,1), and radii 0 ≤ B < A ≤ 1. Apply the two filters along e with b first and divide by the real output trace. The largest Euclidean secant ratio for one input on each sphere is attained by inputs in the plane spanned by e and j.

For fixed axial coordinates, the two signed meridian endpoints give the extreme input chord lengths allowed by the transverse norms. The exact squared ratio is a term independent of relative azimuth plus a correction divided by the squared input chord. The sign of the correction selects the appropriate endpoint. The radius gap keeps this divisor positive. The reduced quotient reaches a maximum on the product of the two circles.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBlochMixedRadius.aligned_mixed_radius_secant`
- Dependency: [D5/S3/Geometry/Lorentz/QuaternionBlochNoncentral](QuaternionBlochNoncentral.md)
