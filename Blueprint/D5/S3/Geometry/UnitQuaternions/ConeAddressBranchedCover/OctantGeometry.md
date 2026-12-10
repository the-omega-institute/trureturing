# Orientations and curvature of the branched octant double covers

## Abstract

Orientations and curvature of the four simply branched octant double covers

**Theorem 1.1 (Nonorientability of the four double lifts).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.simply_branched_nonorientable`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.simply_branched_nonorientable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An orientation of the lifted faces must induce opposite directions on every glued edge. Sheet renaming preserves this condition. Each of the four normalized gluings has a closed chain of edges on one sheet that reverses the orientation of its initial face.

**Theorem 1.2 (The angle at every lifted cone).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.octant_cone_angle`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.octant_cone_angle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A corner at a filled vertex is specified by a position in its six-edge base link and a sheet. The twelve right angles of those octants sum to six pi.

**Theorem 1.3 (Spherical excess and vertex deficits of the lifted octants).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.octant_curvature`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.octant_curvature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sixteen faces each contribute spherical excess pi over two. The four filled vertices each contribute deficit minus four pi. Their sum is minus eight pi, twice pi times the alternating count of cells.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.octant_cone_angle`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.octant_curvature`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.simply_branched_nonorientable`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing](CellGluing.md)
