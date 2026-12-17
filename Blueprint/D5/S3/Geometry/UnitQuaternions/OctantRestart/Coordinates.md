# Projective coordinates for corner and central returns

## Abstract

Projective coordinates for corner and central returns

**Theorem 1.1 (The marked edge-sum corner map).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantRestart/Coordinates.marked_corner_projective_map`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantRestart/Coordinates.marked_corner_projective_map` (`✓ std3`). ∎

*Citation.* loning (2026). *Directional probability laws for repeated octant returns*. URL: <https://github.com/the-omega-institute/trureturing-requests/issues/1594#issuecomment-7436065631>.

*Commentary.*

Take the first child of the actual integer subdivision. Iterating the edge-sum rule gives columns with first coordinates one, n and n. Normalizing their coordinate sum gives the local projective map.

**Theorem 1.2 (The opposite-edge central map).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantRestart/Coordinates.central_projective_map`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantRestart/Coordinates.central_projective_map` (`✓ std3`). ∎

*Citation.* loning (2026). *Directional probability laws for repeated octant returns*. URL: <https://github.com/the-omega-institute/trureturing-requests/issues/1594#issuecomment-7436065631>.

*Commentary.*

Label each central child column by its opposite vertex as in the source. This cyclic reordering of the boundary traversal columns gives a centered scaling by minus one half at each step. The theorem identifies the projective map of the actual repeated edge sums.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantRestart/Coordinates.central_projective_map`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantRestart/Coordinates.marked_corner_projective_map`
- Dependency: [D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame](../OctantEdgeSumFrame.md)
