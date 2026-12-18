# Projective volume of a polar-clipped hyperideal cell

## Abstract

Projective volume of a polar-clipped hyperideal cell

**Theorem 1.1 (The literal polar inequalities uniformly exclude ideal directions).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.timelike_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.timelike_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the largest and second-largest barycentric coordinates. The first polar inequality forces a quantitative lower bound on the second coordinate. The sum of their two polar evaluations is strictly negative, giving an explicit global margin from the light cone, without angle or realization hypotheses.

**Theorem 1.2 (The corrected slice metric has the physical Gram determinant).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.polar_chart`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.polar_chart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal basis consists of the affine ray and three coordinate differences, so its determinant has absolute value one. Schur elimination of the ray gives the determinant of the normalized hyperboloid metric, whose square root is the physical cell density. This endpoint concerns the metric matrix, not global integration or the fixed-carrier quotient atlas.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.polar_chart`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.timelike_margin`
