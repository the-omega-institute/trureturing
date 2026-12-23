# The connected covering of the punctured bottle

## Abstract

The connected covering of the punctured bottle

**Theorem 1.1 (Covering projection after removing the vertices).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalPuncturedCover.regularProjection_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalPuncturedCover.regularProjection_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restrict the projection to the punctured bottle and its full inverse image. The local covering theorem supplies covering charts in these two subspace topologies.

**Theorem 1.2 (The punctured frame surface is path connected).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalPuncturedCover.punctured_frame_space_path_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalPuncturedCover.punctured_frame_space_path_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Points over a bottle vertex develop to signed coordinate axes. Each axis value has a finite fiber, so only finitely many points are removed. Around every point, a small chart ball minus those points is path connected by the planar complement theorem. An open separation of the punctured surface would extend to disjoint closed sets covering the completed surface, contradicting its connectedness. The punctured surface is locally path connected, so it is path connected.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalPuncturedCover.punctured_frame_space_path_connected`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalPuncturedCover.regularProjection_cover`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalBottleRegularCover](SphericalBottleRegularCover.md)
