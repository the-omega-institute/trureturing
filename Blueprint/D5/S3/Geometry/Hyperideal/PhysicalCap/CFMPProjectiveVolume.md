# Polar-cut denominator margin and slice determinant

## Abstract

Polar-cut denominator margin and slice determinant

**Theorem 1.1 (The polar inequalities give a positive uniform normalization margin).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.timelike_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.timelike_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the largest and second-largest barycentric coordinates. The first polar inequality forces a quantitative lower bound on the second coordinate. The sum of their two polar evaluations is strictly negative, giving the bound ε/(48R) for the negative quadratic form.

**Theorem 1.2 (The normalized slice determinant is −det(G)/h⁴).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.polar_chart`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.polar_chart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal basis consists of the affine ray and three coordinate differences, so its determinant has absolute value one. With h equal to the negative Gram square, Schur elimination gives the determinant identity. Interpreting its square root as a hyperbolic volume density requires the Lorentzian signature and the hyperboloid sheet of the geometric model.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.polar_chart`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume.timelike_margin`
- Dependency: [D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity](../ProjectiveVolume/SeamDensity.md)
