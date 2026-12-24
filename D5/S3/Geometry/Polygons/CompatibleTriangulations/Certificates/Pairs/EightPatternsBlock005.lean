/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock005
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock005.covers
   digest: Verify face-set membership for representative batch 005. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block060
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block061
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block062
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block063
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block064
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block065
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block066
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block067
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block068
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block069
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block070
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block071

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock005.covers :
    [Family8Block060.rows,
  Family8Block061.rows,
  Family8Block062.rows,
  Family8Block063.rows,
  Family8Block064.rows,
  Family8Block065.rows,
  Family8Block066.rows,
  Family8Block067.rows,
  Family8Block068.rows,
  Family8Block069.rows,
  Family8Block070.rows,
  Family8Block071.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
