/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock003
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock003.covers
   digest: Verify face-set membership for representative batch 003. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block036
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block037
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block038
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block039
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block040
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block041
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block042
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block043
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block044
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block045
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block046
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block047

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock003.covers :
    [Family8Block036.rows,
  Family8Block037.rows,
  Family8Block038.rows,
  Family8Block039.rows,
  Family8Block040.rows,
  Family8Block041.rows,
  Family8Block042.rows,
  Family8Block043.rows,
  Family8Block044.rows,
  Family8Block045.rows,
  Family8Block046.rows,
  Family8Block047.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
