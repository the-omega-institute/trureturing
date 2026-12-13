/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/LowerGeometry
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Geometric reduction to bounded cut certificates. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CutCertificates
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.Horizontal

/-! Geometric reduction to bounded cut certificates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces (Axis latticePoint)
open D5.S3.Geometry.Polygons.Roldan.Classification (side)
open private complement_region from D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.YExclusion
open private cut_lower_limit cut_upper_limit from D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.LargeReduction

def RejectCut (n k : ℤ) : Prop :=
  ∀ (a : Axis), a ≠ .y → ∀ (u : Bool) (t l : ℤ) (b : Axis),
    t ∈ levelRange n → l ∈ levelRange n →
    nearAt n (capComplement n k) a t u →
    fits n k (fastArea (clip (clip (capComplement n k) a t (!u)) b l false)) →
    fits n k (fastArea (clip (clip (capComplement n k) a t (!u)) b l true)) → False

theorem fits_piece {n k : ℤ} {p : Pieces4} {i : Fin 4}
    (hn : 0 ≤ n) (hk : 0 ≤ k) (hkn : k ≤ n)
    (hp : Partitions n p) (hd : defect p = 2)
    (hcap : piece p i = (top n (n-k)).region)
    (j : Fin 4) : fits n k (area p j) := by
  have hc : area p i = capArea n k := (area_of_region hcap).trans (top_cap_area hk hkn)
  refine ⟨near_piece hn hp hd j, ?_, ?_⟩
  · simpa only [hc,hd] using area_le_area_add_defect p j i
  · simpa only [hc,hd] using area_le_area_add_defect p i j

theorem pell_of_complement_chord {n k : ℤ} {p : Pieces4} {i : Fin 4}
    (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n)
    (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p = 2)
    (hcap : piece p i = (top n (n-k)).region)
    (hR : RejectCut n k)
    (hT : ThreeBounds.TwoChordForm (capComplement n k) (complementPieces p i)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1 := by
  obtain ⟨σ,a,b,t,l,u,hA,hB,hC⟩ := hT
  let j := i.succAbove (σ 0)
  let r := i.succAbove (σ 1)
  let o := i.succAbove (σ 2)
  simp only [complement_region] at hA hB hC
  have eA : piece p j = (capComplement n k).region ∩ side a t u := by cases u <;> exact hA
  have eB : piece p r = (capComplement n k).region ∩ side a t (!u) ∩ b.lower l := by
    cases u <;> exact hB
  have eC : piece p o = (capComplement n k).region ∩ side a t (!u) ∩ b.upper l := by
    cases u <;> exact hC
  have hl : -n < l := cut_lower_limit hp b (by
    rw [eB, Set.inter_assoc]
    exact Set.inter_subset_inter_right _ Set.inter_subset_right)
  have hu : l < (if b = .y then k else n) := cut_upper_limit hp b (by
    rw [eC, Set.inter_assoc]
    exact Set.inter_subset_inter_right _ Set.inter_subset_right)
  have tl : -n < t := cut_lower_limit (k := k) hp a (j := if u then r else j) (by
    cases u
    · change piece p j ⊆ _
      rw [eA]
      exact Set.Subset.rfl
    · simpa [eB,side] using
        (Set.inter_subset_left : (capComplement n k).region ∩ a.lower t ∩ b.lower l ⊆ _))
  have tu : t < (if a = .y then k else n) := cut_upper_limit (k := k) hp a (j := if u then j else r) (by
    cases u
    · simpa [eB,side] using
        (Set.inter_subset_left : (capComplement n k).region ∩ a.upper t ∩ b.lower l ⊆ _)
    · change piece p j ⊆ _
      rw [eA]
      exact Set.Subset.rfl)
  by_cases ea : a = .y
  · subst a
    exact hp.pell_of_horizontal_isolating_cut hn hk hkn tl.le (by simpa using tu.le) hnc hd
      (Fin.ne_succAbove i (σ 0)) hcap u (by cases u <;> exact eA)
  · have hAreaA : area p j = fastArea (clip (capComplement n k) a t u) :=
      piece_clip_area (eA.trans (clip_region ..).symm)
    have hAreaB : area p r = fastArea (clip (clip (capComplement n k) a t (!u)) b l false) :=
      piece_clip_area (by rw [clip_region,clip_region]; exact eB)
    have hAreaC : area p o = fastArea (clip (clip (capComplement n k) a t (!u)) b l true) :=
      piece_clip_area (by rw [clip_region,clip_region]; exact eC)
    have hnt : t ≤ n := by split at tu <;> omega
    have hnl : l ≤ n := by split at hu <;> omega
    exact (hR a ea u t l b (mem_levelRange tl.le hnt) (mem_levelRange hl.le hnl)
      (by unfold nearAt; rw [← hAreaA]; exact near_piece (by omega) hp hd j)
      (hAreaB ▸ fits_piece (by omega) hk.le hkn.le hp hd hcap r)
      (hAreaC ▸ fits_piece (by omega) hk.le hkn.le hp hd hcap o)).elim

theorem no_small_y {n k : ℤ} {p : Pieces4} {i : Fin 4} (hn : 0 ≤ n) (hkn : k ≤ n)
    (hp : Partitions n p) (hd : defect p = 2) (hcheck : ∀ o, smallYCheck n k o = true)
    (hY : ThreeBounds.YForm (capComplement n k) (complementPieces p i)) : False := by
  obtain ⟨σ,x,y,o,ha,eA,eB,eC⟩ := hY
  have hxy : -n ≤ x ∧ x ≤ n ∧ -n ≤ y ∧ y ≤ k := by
    simp only [capComplement,hex,Bounds.strict,latticePoint,Set.mem_ofPred_eq,Int.cast_neg] at ha
    have ha' : ((-n : ℤ) : ℝ) < (x : ℝ) := by simpa only [Int.cast_neg] using ha.1
    have hb' : ((-n : ℤ) : ℝ) < (y : ℝ) := by simpa only [Int.cast_neg] using ha.2.2.1
    exact ⟨(by exact_mod_cast ha'.le), (by exact_mod_cast ha.2.1.le),
      (by exact_mod_cast hb'.le), (by exact_mod_cast ha.2.2.2.1.le)⟩
  simp only [complement_region] at eA eB eC
  have hAreaA : area p (i.succAbove (σ 0)) = fastArea (yA (capComplement n k) x y o) :=
    piece_clip_area (by rw [yA, clip_region, clip_region]; cases o <;> exact eA)
  have hAreaB : area p (i.succAbove (σ 1)) = fastArea (yB (capComplement n k) x y o) :=
    piece_clip_area (by rw [yB, clip_region, clip_region]; cases o <;> exact eB)
  have hAreaC : area p (i.succAbove (σ 2)) = fastArea (yC (capComplement n k) x y o) :=
    piece_clip_area (by rw [yC, clip_region, clip_region]; cases o <;> exact eC)
  exact smallYCheck_sound n k o (hcheck o) x y (mem_levelRange hxy.1 hxy.2.1)
    (mem_levelRange hxy.2.2.1 (hxy.2.2.2.trans hkn))
    (hAreaA ▸ near_piece hn hp hd _) (hAreaB ▸ near_piece hn hp hd _) (hAreaC ▸ near_piece hn hp hd _)

end D5.S3.Geometry.Polygons.Roldan.FourPiece.Lower
