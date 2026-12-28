# Global shared-owner translated-cosh radial determinant law

## Abstract

CFMPRadialTopology

**Theorem 1.1 (Exact translated-cosh Gram quartic).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_det`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The negative original Gram determinant is the exact quartic in the common positive radial parameter, with opposite-pair discriminant and adjacent-slot quadratic coefficient.

**Theorem 1.2 (Nonnegative cubic coefficient under nonnegative discriminant).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.cubic_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.cubic_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive six-slot coefficients, nonnegative opposite-pair discriminant implies nonnegative cubic coefficient; the algebra covers repeated equal coefficients.

**Theorem 1.3 (Derivative-free positive quartic radial shrink).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.polynomial_shrink`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.polynomial_shrink` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the stated coefficient sign condition, strict positivity at unit radius implies strict positivity at every positive radius at most one.

**Theorem 1.4 (Actual original Gram radial shrink).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_ordinary_shrink`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_ordinary_shrink` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary positive translated-cosh coefficients, a strictly negative actual original Gram determinant at unit radius remains strictly negative on every smaller positive radius.

**Theorem 1.5 (All positive radii under nonnegative discriminant).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_ordinary_all_scales`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_ordinary_all_scales` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual original Gram determinant is strictly negative for every positive radial parameter whenever the opposite-pair discriminant is nonnegative.

**Theorem 1.6 (Ordered actual Gram radial no-reentry).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_ordinary_ordered`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_ordinary_ordered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Strictly negative original Gram determinant at any positive radius implies strictly negative determinant at every smaller positive radius, without a normalization assumption.

**Theorem 1.7 (Universal shared-owner ordinary determinant preservation).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.shared_carrier_radial_shrink`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.shared_carrier_radial_shrink` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary tetrahedron and owner types with any six-slot owner map, all literal Gram signs remain strict on every smaller positive radial parameter simultaneously. Owner repetitions are permitted. The global analytic diffeomorphism and smooth zero-angle limit are separately established in the written source.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.cubic_nonneg`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.polynomial_shrink`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_det`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_ordinary_all_scales`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_ordinary_ordered`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.radial_ordinary_shrink`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRadialTopology.shared_carrier_radial_shrink`
- Dependency: [D5/S3/Geometry/Hyperideal/OriginalCosineDeterminantInterface](../OriginalCosineDeterminantInterface.md)
