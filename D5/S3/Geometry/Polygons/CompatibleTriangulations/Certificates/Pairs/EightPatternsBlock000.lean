/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock000
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock000.covers
   digest: Verify face-set membership for representative batch 000. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block000
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block001
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block002
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block003
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block004
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block005
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block006
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block007
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block008
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block009
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block010
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block011

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock000.covers :
    [Family8Block000.rows,
  Family8Block001.rows,
  Family8Block002.rows,
  Family8Block003.rows,
  Family8Block004.rows,
  Family8Block005.rows,
  Family8Block006.rows,
  Family8Block007.rows,
  Family8Block008.rows,
  Family8Block009.rows,
  Family8Block010.rows,
  Family8Block011.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
