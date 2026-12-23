/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock001
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns.checkPairs_sound; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPatternsBlock001.covers
   digest: Verify face-set membership for representative batch 001. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPairPatterns
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block012
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block013
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block014
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block015
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block016
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block017
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block018
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block019
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block020
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block021
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block022
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Part1.Family8Block023

namespace CompatibleTriangulations

open PackedSignSearch

theorem EightPatternsBlock001.covers :
    [Family8Block012.rows,
  Family8Block013.rows,
  Family8Block014.rows,
  Family8Block015.rows,
  Family8Block016.rows,
  Family8Block017.rows,
  Family8Block018.rows,
  Family8Block019.rows,
  Family8Block020.rows,
  Family8Block021.rows,
  Family8Block022.rows,
  Family8Block023.rows].flatten.all
      (fun row => list8Patterns.contains (pattern row)) = true := by
  decide +kernel

end CompatibleTriangulations
