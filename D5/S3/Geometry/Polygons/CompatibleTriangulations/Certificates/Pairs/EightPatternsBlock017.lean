/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock017
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock017.covers
   digest: Verify face-set membership for representative batch 017. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block204
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block205
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block206
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block207

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock017.covers :
    [Family8Block204.rows,
  Family8Block205.rows,
  Family8Block206.rows,
  Family8Block207.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
