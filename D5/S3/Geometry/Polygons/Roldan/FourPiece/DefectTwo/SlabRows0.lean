/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SlabRows0
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Kernel checks for side-two slabs in first-coordinate interval 1. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabData

/-! Kernel checks for side-two slabs in first-coordinate interval 1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem row_0 : rowCheck (-2,-1) (-2,-1) = true := by decide +kernel
private theorem row_1 : rowCheck (-2,-1) (-2,0) = true := by decide +kernel
private theorem row_2 : rowCheck (-2,-1) (-2,1) = true := by decide +kernel
private theorem row_3 : rowCheck (-2,-1) (-2,2) = true := by decide +kernel
private theorem row_4 : rowCheck (-2,-1) (-1,0) = true := by decide +kernel
private theorem row_5 : rowCheck (-2,-1) (-1,1) = true := by decide +kernel
private theorem row_6 : rowCheck (-2,-1) (-1,2) = true := by decide +kernel
private theorem row_7 : rowCheck (-2,-1) (0,1) = true := by decide +kernel
private theorem row_8 : rowCheck (-2,-1) (0,2) = true := by decide +kernel
private theorem row_9 : rowCheck (-2,-1) (1,2) = true := by decide +kernel

theorem rows_0 (Y : ℤ × ℤ) (hY : Y ∈ intervalList) : rowCheck (-2,-1) Y = true := by
  simp only [intervalList,List.mem_cons,List.not_mem_nil,or_false] at hY
  rcases hY with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab
