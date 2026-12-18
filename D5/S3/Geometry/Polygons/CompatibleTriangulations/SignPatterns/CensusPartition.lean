/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/CensusPartition
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Census partition for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.OrbitCoverage

namespace CompatibleTriangulations

namespace PackedSignSearch

variable {P : Nat → Bool}

theorem fill_partition (front tail : List (List Constraint)) (index mask : Nat) :
    fill (front ++ tail) index mask =
      (fill front index mask).flatMap (fill tail (index + front.length)) := by
  induction front generalizing index mask with
  | nil => simp [fill]
  | cons ready rest ih =>
      have shift : index + 1 + rest.length = index + (ready :: rest).length := by
        simp only [List.length_cons]
        omega
      rw [List.cons_append]
      simp only [fill, List.flatMap_append]
      congr 1
      all_goals split <;> simp [ih, shift]

def censusPrefixes (n depth : Nat) : List Nat :=
  fill ((schedule n).take depth) 0 0

def finishCensus (n depth mask : Nat) : List Nat :=
  fill ((schedule n).drop depth) (((schedule n).take depth).length) mask

theorem census_partition (n depth : Nat) :
    census n = (censusPrefixes n depth).flatMap (finishCensus n depth) := by
  unfold censusPrefixes finishCensus census
  have h := fill_partition ((schedule n).take depth) ((schedule n).drop depth) 0 0
  simpa only [List.take_append_drop, Nat.zero_add] using h

def checkSuffix (n depth : Nat) (index : Array (Nat × Nat))
    (rows : Array FamilyRow) (mask : Nat) : Bool :=
  (finishCensus n depth mask).all fun leaf =>
    (coveringTransform (n:=n) leaf index rows).isSome

theorem coverCensus_of_prefixes (n depth : Nat) (rows : List FamilyRow)
    (h : (censusPrefixes n depth).all (checkSuffix n depth (rowIndex rows) rows.toArray) = true) :
    coverCensus n rows = true := by
  unfold coverCensus
  rw [census_partition n depth, List.all_flatMap]
  exact h

end PackedSignSearch

end CompatibleTriangulations
