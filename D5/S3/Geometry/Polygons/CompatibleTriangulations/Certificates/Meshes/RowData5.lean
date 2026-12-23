/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/RowData5
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/RowData5.rows5_check
   digest: Row data5 for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FamilyRows

namespace CompatibleTriangulations

open PackedSignSearch

def rows5 : List FamilyRow := [
  ⟨0, 288901, [(69,2424007963664)]⟩,
  ⟨512, 34948, [(180,45333079599954049)]⟩,
  ⟨896, 4227, [(348,6324382120002)]⟩
]

theorem rows5_check : (rows5.all (FamilyRow.check 4)) = true := by
  decide +kernel

end CompatibleTriangulations
