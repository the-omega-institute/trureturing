/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock014
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock014.covers
   digest: Verify face-set membership for representative batch 014. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block168
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block169
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block170
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block171
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block172
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block173
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block174
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block175
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block176
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block177
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block178
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block179

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock014.covers :
    [Family8Block168.rows,
  Family8Block169.rows,
  Family8Block170.rows,
  Family8Block171.rows,
  Family8Block172.rows,
  Family8Block173.rows,
  Family8Block174.rows,
  Family8Block175.rows,
  Family8Block176.rows,
  Family8Block177.rows,
  Family8Block178.rows,
  Family8Block179.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
