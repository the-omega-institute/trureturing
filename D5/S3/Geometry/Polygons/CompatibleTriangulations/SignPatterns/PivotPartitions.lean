/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PivotPartitions
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Pivot partitions for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PivotOrbit

namespace CompatibleTriangulations

namespace PackedSignSearch

theorem fillWith_partition (required : Nat → Bool)
    (front tail : List (List Constraint)) (index mask : Nat) :
    fillWith required (front ++ tail) index mask =
      (fillWith required front index mask).flatMap
        (fillWith required tail (index + front.length)) := by
  induction front generalizing index mask with
  | nil => simp [fillWith]
  | cons ready rest ih =>
      have shift : index + 1 + rest.length = index + (ready :: rest).length := by
        simp only [List.length_cons]
        omega
      rw [List.cons_append]
      simp only [fillWith]
      cases required index <;>
        by_cases hf : ready.all (validAt (extendBit mask index false)) = true <;>
        by_cases ht : ready.all (validAt (extendBit mask index true)) = true <;>
        simp [hf, ht, List.flatMap_append, ih, shift]

def pivotHeads (n depth : Nat) [NeZero n] : List Nat :=
  fillWith (pivotBit n) ((schedule n).take depth) 0 0

def pivotTail (n depth : Nat) [NeZero n] (mask : Nat) : List Nat :=
  fillWith (pivotBit n) ((schedule n).drop depth) (((schedule n).take depth).length) mask

theorem pivotCensus_partition (n depth : Nat) [NeZero n] :
    pivotCensus n = (pivotHeads n depth).flatMap (pivotTail n depth) := by
  unfold pivotHeads pivotTail pivotCensus
  have h := fillWith_partition (pivotBit n) ((schedule n).take depth) ((schedule n).drop depth) 0 0
  simpa only [List.take_append_drop, Nat.zero_add] using h

theorem pivotCoverage_of_partitions (n depth : Nat) (rows : List FamilyRow)
    (h : (pivotHeads (n+1) depth).all (fun mask =>
      (pivotTail (n+1) depth mask).all fun leaf =>
        (fastCoveringTransform (n:=n+1) leaf (rowIndex rows) rows.toArray).isSome) = true) :
    checkPivotCoverage n rows = true := by
  unfold checkPivotCoverage
  rw [pivotCensus_partition (n+1) depth, List.all_flatMap]
  exact h

end PackedSignSearch

end CompatibleTriangulations
