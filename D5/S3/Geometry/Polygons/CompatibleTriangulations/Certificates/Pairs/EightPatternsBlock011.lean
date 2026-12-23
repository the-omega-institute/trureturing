/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock011
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock011.covers
   digest: Verify face-set membership for representative batch 011. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block132
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block133
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block134
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block135
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block136
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block137
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block138
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block139
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block140
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block141
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block142
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block143

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock011.covers :
    [Family8Block132.rows,
  Family8Block133.rows,
  Family8Block134.rows,
  Family8Block135.rows,
  Family8Block136.rows,
  Family8Block137.rows,
  Family8Block138.rows,
  Family8Block139.rows,
  Family8Block140.rows,
  Family8Block141.rows,
  Family8Block142.rows,
  Family8Block143.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
