/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SideTwo
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Necessity.pell_of_defect_two; premises=D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SideTwo.sideTwoEnumeration,D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/SideTwo.sideTwoBranches
   digest: Exclusion of defect two on side two by finite exact covers. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.LowerArea
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.SlabData

/-! Exclusion of defect two on side two by finite exact covers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Slab
open D5.S3.Geometry.Polygons.Roldan.Lattice

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def sideTwoEnumeration : SlabEnumeration where
  table := candidates
  checked := by
    intro X hX Y hY
    simp only [intervalList,List.mem_cons,List.not_mem_nil,or_false] at hX hY
    rcases hX with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hY with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def firstCell : Cell := ⟨-2,-1,true⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
def sideTwoBranches : CoverBranches sideTwoEnumeration.table 3 firstCell baseCells.tail where
  choices := firstChoices
  firstChecked := by decide +kernel
  exhausted := by
    intro q hq
    simp only [firstChoices,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem all_slabs_connected :
    ∀ X ∈ intervalList, ∀ Y ∈ intervalList, ∀ S ∈ intervalList,
      connectedCheck (slabCells (box X Y S)) = true :=
  fun _ hX _ hY _ hS => (rowCheck_sound (sideTwoEnumeration.checked _ hX _ hY) hS).1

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
  have hcand (i : Fin 4) : ∃ q ∈ sideTwoEnumeration.table, q.toFinset = p i := by
    obtain ⟨X,hX,Y,hY,S,hS,hEq⟩ := convex_piece_is_slab (hp.nonempty i) (inHex i) (hp.convex i)
    let q := slabCells (box X Y S)
    have hN : q.Nodup := baseCells_nodup.filter _
    have hlen : (p i).card = q.length := by
      rw [← hEq]
      exact List.toFinset_card_of_nodup hN
    refine ⟨q, (rowCheck_sound (sideTwoEnumeration.checked _ hX _ hY) hS).2 ?_, hEq⟩
    rw [← hlen]
    exact ha i
  have hrem (c : Cell) : c ∈ baseCells ↔ ∃ i ∈ (Finset.univ : Finset (Fin 4)), c ∈ p i := by
    rw [mem_baseCells, ← hp.cover, Finset.mem_biUnion]
  have h := coverSearch_complete hp hnc sideTwoEnumeration.table hcand 4 Finset.univ baseCells []
    (by decide) hrem (by simp)
  have head : baseCells = firstCell :: baseCells.tail := by decide +kernel
  rw [head, sideTwoBranches.search_eq_false] at h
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
