# Exact global owner-angle support

## Abstract

Exact global owner-angle support

**Theorem 1.1 (Exact tetrahedron fractional angle support).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport.local_support_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport.local_support_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every signed six-edge objective, the unit-vertex-budget tetrahedron angle body has its support attained by one of the fourteen explicit packets. The upper bound uses a constructive nonnegative four-vertex price certificate, not an assumed extremal description of the angle polytope.

**Theorem 1.2 (Exact support on literal face-pairing cone-angle owners).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport.actual_owner_support_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport.actual_owner_support_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected actual pairing quotient P and angle aggregation M, with local vertex budgets Q, give the exact global support as a sum of tetrahedron packet supports. Every edge occurrence is retained even when several slots have the same owner. The bound is attained by an allowed actual angle allocation.

**Theorem 1.3 (Uniform strict angle allocation around the full-turn target).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport.actual_degree_seven_angle_box`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport.actual_degree_seven_angle_box` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite actual face pairing with all occurrence degrees at least seven, every target within one third of the vertex cap about twice the cap is realized by strictly positive occurrence angles and strictly feasible local vertex budgets. Equal sharing uses the inherited occurrence degree and the protected owner sum. This is a global combinatorial angle allocation result; the extended co-volume projection and genuine nonflat metric realization are separate mathematical questions.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport.actual_degree_seven_angle_box`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport.actual_owner_support_exact`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalAngleSupport.local_support_exact`
- Dependency: [D5/S3/Geometry/Hyperideal/ActualCornerTransport](../ActualCornerTransport.md)
- Dependency: [D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality](FiniteCoverLocality.md)
