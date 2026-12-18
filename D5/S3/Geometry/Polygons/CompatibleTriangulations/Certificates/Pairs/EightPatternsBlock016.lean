/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock016
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock016.covers
   digest: Verify face-set membership for representative batch 016. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block192
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block193
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block194
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block195
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block196
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block197
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block198
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block199
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block200
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block201
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block202
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block203

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock016.covers :
    [Family8Block192.rows,
  Family8Block193.rows,
  Family8Block194.rows,
  Family8Block195.rows,
  Family8Block196.rows,
  Family8Block197.rows,
  Family8Block198.rows,
  Family8Block199.rows,
  Family8Block200.rows,
  Family8Block201.rows,
  Family8Block202.rows,
  Family8Block203.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
