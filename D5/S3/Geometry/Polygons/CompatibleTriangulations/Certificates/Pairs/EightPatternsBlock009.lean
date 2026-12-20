/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock009
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock009.covers
   digest: Verify face-set membership for representative batch 009. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block108
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block109
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block110
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block111
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block112
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block113
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block114
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block115
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block116
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block117
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block118
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part2.Family8Block119

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock009.covers :
    [Family8Block108.rows,
  Family8Block109.rows,
  Family8Block110.rows,
  Family8Block111.rows,
  Family8Block112.rows,
  Family8Block113.rows,
  Family8Block114.rows,
  Family8Block115.rows,
  Family8Block116.rows,
  Family8Block117.rows,
  Family8Block118.rows,
  Family8Block119.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
