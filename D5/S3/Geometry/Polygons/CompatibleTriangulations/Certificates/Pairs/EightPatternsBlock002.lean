/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock002
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock002.covers
   digest: Verify face-set membership for representative batch 002. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block024
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block025
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block026
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block027
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block028
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block029
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block030
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block031
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block032
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block033
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block034
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block035

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock002.covers :
    [Family8Block024.rows,
  Family8Block025.rows,
  Family8Block026.rows,
  Family8Block027.rows,
  Family8Block028.rows,
  Family8Block029.rows,
  Family8Block030.rows,
  Family8Block031.rows,
  Family8Block032.rows,
  Family8Block033.rows,
  Family8Block034.rows,
  Family8Block035.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
