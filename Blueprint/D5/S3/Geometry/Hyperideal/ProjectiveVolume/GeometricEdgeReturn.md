# Lorentz seam return and the oriented complex normal cocycle

## Abstract

Lorentz seam return and the oriented complex normal cocycle.

**Theorem 1.1 (The actual linear seams fix the axial factor and give the normal transport multiplier).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn.geometric_return_cocycle`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn.geometric_return_cocycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the Lorentz axial-plane times complex-normal-plane chart, a specified geometric tour gives an incoming and outgoing ray in every normal plane, with the outgoing ray obtained by the oriented sector-angle phase. Each seam is real-linear, preserves the Lorentz bilinear form, fixes both specified ordered independent axial endpoint vectors, has a unit outgoing normal vector, matches it exactly as a vector to the next incoming representative, and has positive normal handedness. The real-coordinate ray-aligned map is reused from CFMPEdgeReturn. If the incoming and final rays are u and v and the angle list is θ, the composite sends (a,z) to (a,v z/(u exp(i sum θ))).

**Theorem 1.2 (A closed ray tour of total angle 2π has identity ambient linear return).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn.geometric_meridian_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn.geometric_meridian_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same geometric-tour conditions, if the last ray equals the incoming one and the sector angles sum to exactly 2π, the composite is identity on every axial and normal vector. The hypotheses must be verified for the supplied seam family, including the ray match and positive handedness. This establishes linear return and supplies one step toward a local geometric chart.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn.geometric_meridian_identity`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn.geometric_return_cocycle`
- Dependency: [D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn](../PhysicalCap/CFMPEdgeReturn.md)
