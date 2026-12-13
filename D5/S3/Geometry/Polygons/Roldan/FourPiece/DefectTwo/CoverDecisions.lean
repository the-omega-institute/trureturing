/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/CoverDecisions
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Kernel certificates excluding side-two exact covers. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabData

/-! Kernel certificates excluding side-two exact covers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab
open D5.S3.Geometry.Polygons.Roldan.Lattice

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def firstCell : Cell := ⟨-2,-1,true⟩

theorem head_baseCells : baseCells = firstCell :: baseCells.tail := by decide +kernel

private theorem first_check : candidates.all (fun q =>
    !(decide (firstCell ∈ q)) || decide (q ∈ firstChoices)) = true := by decide +kernel

private theorem branch_0 : coverSearch candidates 3 (remainingAfter baseCells shape_0) [shape_0] = false := by decide +kernel
private theorem branch_1 : coverSearch candidates 3 (remainingAfter baseCells shape_1) [shape_1] = false := by decide +kernel
private theorem branch_2 : coverSearch candidates 3 (remainingAfter baseCells shape_2) [shape_2] = false := by decide +kernel
private theorem branch_3 : coverSearch candidates 3 (remainingAfter baseCells shape_3) [shape_3] = false := by decide +kernel
private theorem branch_4 : coverSearch candidates 3 (remainingAfter baseCells shape_4) [shape_4] = false := by decide +kernel
private theorem branch_5 : coverSearch candidates 3 (remainingAfter baseCells shape_5) [shape_5] = false := by decide +kernel
private theorem branch_6 : coverSearch candidates 3 (remainingAfter baseCells shape_6) [shape_6] = false := by decide +kernel
private theorem branch_7 : coverSearch candidates 3 (remainingAfter baseCells shape_7) [shape_7] = false := by decide +kernel
private theorem branch_8 : coverSearch candidates 3 (remainingAfter baseCells shape_8) [shape_8] = false := by decide +kernel
private theorem branch_9 : coverSearch candidates 3 (remainingAfter baseCells shape_9) [shape_9] = false := by decide +kernel
private theorem branch_10 : coverSearch candidates 3 (remainingAfter baseCells shape_10) [shape_10] = false := by decide +kernel

private theorem firstBranch (q : List Cell) (hq : q ∈ firstChoices) :
    coverSearch candidates 3 (remainingAfter baseCells q) [q] = false := by
  simp only [firstChoices,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch_0
  · exact branch_1
  · exact branch_2
  · exact branch_3
  · exact branch_4
  · exact branch_5
  · exact branch_6
  · exact branch_7
  · exact branch_8
  · exact branch_9
  · exact branch_10

theorem no_cover : coverSearch candidates 4 baseCells [] = false := by
  conv_lhs => arg 3; rw [head_baseCells]
  rw [coverSearch]
  apply List.any_eq_false.mpr
  intro q hq
  by_cases h : firstCell ∈ q
  · have hF := List.all_eq_true.mp first_check q hq
    simp only [h,decide_true,Bool.not_true,Bool.false_or] at hF
    have hB := firstBranch q (of_decide_eq_true hF)
    rw [← head_baseCells] at *
    rw [hB]
    simp
  · simp [eligible,h]

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab
