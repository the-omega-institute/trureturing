/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock006
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock006.covers
   digest: Verify face-set membership for representative batch 006. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block072
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block073
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block074
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block075
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block076
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block077
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block078
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block079
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block080
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block081
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block082
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block083

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock006.covers :
    [Family8Block072.rows,
  Family8Block073.rows,
  Family8Block074.rows,
  Family8Block075.rows,
  Family8Block076.rows,
  Family8Block077.rows,
  Family8Block078.rows,
  Family8Block079.rows,
  Family8Block080.rows,
  Family8Block081.rows,
  Family8Block082.rows,
  Family8Block083.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
