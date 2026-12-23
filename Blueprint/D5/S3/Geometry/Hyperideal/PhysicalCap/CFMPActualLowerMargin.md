# Exact lower margins on the mixed-cap carrier

## Abstract

Exact lower margins on the mixed-cap carrier

**Theorem 1.1 (Every full-turn owner lies above its exact dyadic lower face).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin.actual_owner_least_guard_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin.actual_owner_least_guard_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The shared coordinate is the original raw cosh edge coordinate. The exact sector degree selects the least guard exponent; comparing it with the full turn and the monotone rational floor excludes the closed lower interval. This is a statement about solutions, not an existence assertion.

**Theorem 1.2 (All owner coordinates are strictly above one plus one over 16384).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin.actual_all_owners_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin.actual_all_owners_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proof uses the literal mixed-cap inventory of the 160-tetrahedron carrier and corrected face-cofactor angles. It preserves repeated incidences as actual sector multiplicities.

**Theorem 1.3 (A degree-six full-turn owner is strictly above seventeen over sixteen).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin.actual_degree_six_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin.actual_degree_six_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The improved bound uses the actual degree, not a rational approximation of an angle. It does not assert an end-to-end hyperbolic metric or CFMP in general.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin.actual_all_owners_margin`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin.actual_degree_six_margin`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin.actual_owner_least_guard_margin`
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualFaceOrder](CFMPActualFaceOrder.md)
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace](CFMPSharpLowerFace.md)
