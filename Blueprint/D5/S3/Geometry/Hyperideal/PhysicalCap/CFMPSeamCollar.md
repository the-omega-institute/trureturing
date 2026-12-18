# Exact hyperideal seam collars from a common face Gram

## Abstract

Exact hyperideal seam collars from a common face Gram

**Theorem 1.1 (A strict face point has an open two-sided metric collar).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.open_metric_collar`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.open_metric_collar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The shared face block supplies the common tangential projection. The two strictly negative full Gram determinants make the two remaining normal squares positive. A negative square-root ratio reverses the omitted coordinate, fixes every point of the shared face, and defines mutually inverse extensions. On an open neighborhood of the strict face point, the target half is precisely the opposite signed half; the normalized radial metric agrees across the extension.

**Theorem 1.2 (The barycentric center supplies the strict point in a hyperideal face).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.actual_hyperideal_face_center_collar`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.actual_hyperideal_face_center_collar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the literal three-by-three face block with its three length coshes greater than one, the face determinant is negative and the common barycentric center obeys every strict nonincident truncation condition. No independent center witness is needed.

**Theorem 1.3 (The split full Gram determinant is the physical corner polynomial).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.fullGram_eq_physicalCorner`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.fullGram_eq_physicalCorner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The labels group the four cross entries by the two physical faces incident to the chosen edge, not by its endpoints. This identifies the scalar of the existing capped determinant certificate. Edge and vertex neighborhoods and a global metric quotient are separate from this face result.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.actual_hyperideal_face_center_collar`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.fullGram_eq_physicalCorner`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.open_metric_collar`
