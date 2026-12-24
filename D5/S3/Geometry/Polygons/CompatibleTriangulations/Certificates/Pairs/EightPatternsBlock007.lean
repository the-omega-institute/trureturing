/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock007
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock007.covers
   digest: Verify face-set membership for representative batch 007. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block084
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block085
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block086
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block087
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block088
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block089
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block090
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block091
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block092
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block093
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block094
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block095

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock007.covers :
    [Family8Block084.rows,
  Family8Block085.rows,
  Family8Block086.rows,
  Family8Block087.rows,
  Family8Block088.rows,
  Family8Block089.rows,
  Family8Block090.rows,
  Family8Block091.rows,
  Family8Block092.rows,
  Family8Block093.rows,
  Family8Block094.rows,
  Family8Block095.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
