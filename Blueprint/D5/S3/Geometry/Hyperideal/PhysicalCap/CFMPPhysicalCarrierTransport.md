# The corrected full-turn carrier and its paired faces

## Abstract

A simultaneous solution of all physical owner turns, with exact paired-face data.

**Theorem 1.1 (The same physical raw cosh edge vector supplies every full turn and paired face).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCarrierTransport.physical_corrected_zero_with_face_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCarrierTransport.physical_corrected_zero_with_face_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the fixed mixed-cap inventory of 160 tetrahedra, index the owner rows by Idx. There exists a single raw cosh edge vector x such that each x_i lies strictly between 1+1/16384 and its capR, each actual owner turn is 2π, and every owner with six sectors has x_i>17/16. For every tetrahedron and each of its six listed owner pairs, the physical owner angle belongs to the open interval (0,π). For each original face label f and cell t<160, take any real coordinate vectors u,v with u_f=v_f=0. The cut predicates agree between the Gram of t and its paired cell, and the corresponding radialCosh expressions coincide. The vertex labels of the Gram are the complementary labels to the owner-edge pair.

The signed residual field 2π − Total(x,i) is continuous on the closed box 1 ≤ x_i ≤ capR(r_i). The turn is zero on the lower face and strictly exceeds 2π on the upper face. The strict cube theorem gives one common curvature zero. The stronger lower margins are obtained after finding this common zero. The actual angle margin and the finite paired-face key verification then give the bounds and face equalities at that same vector. The complete topological gluing and global hyperbolic metric remain written geometric obligations.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCarrierTransport.physical_corrected_zero_with_face_transport`
- Dependency: [D5/S3/Geometry/FixedPoint/StrictBoxFaceZero](../../FixedPoint/StrictBoxFaceZero.md)
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualLowerMargin](CFMPActualLowerMargin.md)
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalMixedCap](CFMPPhysicalMixedCap.md)
