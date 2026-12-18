/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock013
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock013.covers
   digest: Verify face-set membership for representative batch 013. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block156
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block157
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block158
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block159
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block160
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block161
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block162
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block163
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block164
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block165
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block166
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part3.Family8Block167

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock013.covers :
    [Family8Block156.rows,
  Family8Block157.rows,
  Family8Block158.rows,
  Family8Block159.rows,
  Family8Block160.rows,
  Family8Block161.rows,
  Family8Block162.rows,
  Family8Block163.rows,
  Family8Block164.rows,
  Family8Block165.rows,
  Family8Block166.rows,
  Family8Block167.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
