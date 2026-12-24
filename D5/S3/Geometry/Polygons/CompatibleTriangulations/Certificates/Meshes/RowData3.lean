/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/RowData3
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/RowData3.rows3_check
   digest: Row data3 for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FamilyRows

namespace CompatibleTriangulations

open PackedSignSearch

def rows3 : List FamilyRow := [
  ⟨0, 2179, [(1,8704)]⟩
]

theorem rows3_check : (rows3.all (FamilyRow.check 2)) = true := by
  decide +kernel

end CompatibleTriangulations
