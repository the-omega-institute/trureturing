/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/RowData4
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/RowData4.rows4_check
   digest: Row data4 for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FamilyRows

namespace CompatibleTriangulations

open PackedSignSearch

def rows4 : List FamilyRow := [
  ⟨0, 26756, [(5,286106120)]⟩,
  ⟨8, 3203, [(14,320874049)]⟩
]

theorem rows4_check : (rows4.all (FamilyRow.check 3)) = true := by
  decide +kernel

end CompatibleTriangulations
