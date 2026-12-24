/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PackedPivotTail
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/GeometryFromTree.geometry_of_tree_orbits; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PackedPivotTail.checkedPivotTail8_eq
   digest: Packed pivot tail for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.OrbitSignData

namespace CompatibleTriangulations

namespace PackedSignSearch

def pivotSchedule8 : List (List Constraint) :=
  (List.range 56).map fun i =>
    (((List.range 8).flatMap fun a =>
      (List.range 8).flatMap fun b =>
        (List.range 8).flatMap fun c =>
          ((List.range 8).filter (fun d => a < b && b < c && c < d)).map fun d =>
            (fastIndex a b c,fastIndex a b d,fastIndex a c d,fastIndex b c d)).filter (completeAt i))

def pivotBits8 : Nat :=
  ((List.range 8).flatMap fun b =>
    ((List.range 8).filter fun c => 0 < b && b < c).map fun c => fastIndex 0 b c)
    |>.foldl (fun mask i => mask ||| 2^i) 0

theorem pivotSchedule8_eq : pivotSchedule8 = schedule 8 := by decide +kernel

theorem pivotBits8_eq (i : Nat) : pivotBits8.testBit i = pivotBit 8 i := by
  by_cases h : i < 56
  · have allTiny : ∀ j : Fin 56, pivotBits8.testBit j.val = pivotBit 8 j.val := by decide +kernel
    exact allTiny ⟨i,h⟩
  · have hn : 56 ≤ i := Nat.le_of_not_gt h
    have hz : (signKeys 8).length = 56 := by decide
    have hget : (signKeys 8)[i]? = none := List.getElem?_eq_none (by simpa only [hz] using hn)
    have hbits : pivotBits8 < 2^56 := by decide +kernel
    have hbound : pivotBits8 < 2^i := hbits.trans_le (Nat.pow_le_pow_right (by decide) hn)
    rw [Nat.testBit_lt_two_pow hbound]
    simp [pivotBit,hget]

def checkedPivotTail8 (mask : Nat) : List Nat :=
  fillWith (pivotBits8.testBit) (pivotSchedule8.drop 35) 35 mask

theorem checkedPivotTail8_eq (mask : Nat) : checkedPivotTail8 mask = pivotTail 8 35 mask := by
  unfold checkedPivotTail8 pivotTail
  have start : ((schedule 8).take 35).length = 35 := by decide +kernel
  have bits : pivotBits8.testBit = pivotBit 8 := funext pivotBits8_eq
  rw [pivotSchedule8_eq,bits,start]

end PackedSignSearch

end CompatibleTriangulations
