/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SideTwo
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exclusion of defect two on side two by finite exact covers. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.LowerArea
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CoverDecisions
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabRows0
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabRows1
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabRows2
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabRows3
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabRows4
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabRows5
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabRows6
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabRows7
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabRows8
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabRows9

/-! Exclusion of defect two on side two by finite exact covers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab
open D5.S3.Geometry.Polygons.Roldan.Lattice

private theorem checked_rows {X Y : ℤ × ℤ} (hX : X ∈ intervalList) (hY : Y ∈ intervalList) :
    rowCheck X Y = true := by
  simp only [intervalList,List.mem_cons,List.not_mem_nil,or_false] at hX
  rcases hX with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rows_0 Y hY
  · exact rows_1 Y hY
  · exact rows_2 Y hY
  · exact rows_3 Y hY
  · exact rows_4 Y hY
  · exact rows_5 Y hY
  · exact rows_6 Y hY
  · exact rows_7 Y hY
  · exact rows_8 Y hY
  · exact rows_9 Y hY

private theorem all_slabs_connected :
    ∀ X ∈ intervalList, ∀ Y ∈ intervalList, ∀ S ∈ intervalList,
      connectedCheck (slabCells (box X Y S)) = true :=
  fun _ hX _ hY _ hS => (rowCheck_sound (checked_rows hX hY) hS).1

theorem convex_piece_is_slab {s : Finset Cell} (hs : s.Nonempty)
    (hsub : s ⊆ (hex 2).cells) (hv : Convex ℝ (realization s)) :
    ∃ X ∈ intervalList, ∃ Y ∈ intervalList, ∃ S ∈ intervalList,
      (slabCells (box X Y S)).toFinset = s :=
  convex_slab hs hsub hv all_slabs_connected

private theorem baseCells_nodup : baseCells.Nodup := by decide +kernel

theorem no_balanced_four_cover {p : Pieces4} (hp : Partitions 2 p) (hnc : Noncongruent p)
    (ha : ∀ i, 5 ≤ (p i).card ∧ (p i).card ≤ 7) : False := by
  have inHex (i : Fin 4) : p i ⊆ (hex 2).cells := by
    intro c hc
    rw [← hp.cover]
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hc⟩
  have hcand (i : Fin 4) : ∃ q ∈ candidates, q.toFinset = p i := by
    obtain ⟨X,hX,Y,hY,S,hS,hEq⟩ := convex_piece_is_slab (hp.nonempty i) (inHex i) (hp.convex i)
    let q := slabCells (box X Y S)
    have hN : q.Nodup := baseCells_nodup.filter _
    have hlen : (p i).card = q.length := by
      rw [← hEq]
      exact List.toFinset_card_of_nodup hN
    refine ⟨q, (rowCheck_sound (checked_rows hX hY) hS).2 ?_, hEq⟩
    rw [← hlen]
    exact ha i
  have hrem (c : Cell) : c ∈ baseCells ↔ ∃ i ∈ (Finset.univ : Finset (Fin 4)), c ∈ p i := by
    rw [mem_baseCells, ← hp.cover, Finset.mem_biUnion]
  have h := coverSearch_complete hp hnc candidates hcand 4 Finset.univ baseCells []
    (by decide) hrem (by simp)
  rw [no_cover] at h
  contradiction

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

theorem Partitions.no_defect_two_side_two {p : Pieces4}
    (hp : Partitions 2 p) (hnc : Noncongruent p) (hd : defect p = 2) : False := by
  apply Slab.no_balanced_four_cover hp hnc
  intro i
  have h := Lower.near_piece (n := 2) (by decide) hp hd i
  unfold Lower.near area at h
  norm_num at h
  omega

end D5.S3.Geometry.Polygons.Roldan.FourPiece
