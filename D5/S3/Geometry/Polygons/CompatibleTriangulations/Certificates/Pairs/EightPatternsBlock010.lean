/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock010
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock010.covers
   digest: Verify face-set membership for representative batch 010. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block120
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block121
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block122
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block123
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block124
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block125
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block126
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block127
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block128
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block129
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block130
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block131

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock010.covers :
    [Family8Block120.rows,
  Family8Block121.rows,
  Family8Block122.rows,
  Family8Block123.rows,
  Family8Block124.rows,
  Family8Block125.rows,
  Family8Block126.rows,
  Family8Block127.rows,
  Family8Block128.rows,
  Family8Block129.rows,
  Family8Block130.rows,
  Family8Block131.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
