/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/LargePell
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The defect-two Pell condition for sides at least 1425. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.Horizontal

/-! The defect-two Pell condition for sides at least 1425. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces (Axis)
open D5.S3.Geometry.Polygons.Roldan.Classification (side)
open D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry image_eq_of_mem)
open Set

open private complement_region from D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.YExclusion
open private pell_first_x cut_lower_limit cut_upper_limit from D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.LargeReduction

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem Partitions.pell_of_large_side {n : ℤ} {p : Pieces4}
    (hn : 1425 ≤ n) (hp : Partitions n p) (hnc : Noncongruent p) (hd : defect p = 2) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hp.pell_or_twoChord_cap_complement (by omega) hnc hd with h | ⟨i,k,gs,hk,hkn,hcap,_,hT⟩
  · exact h
  let q := oriented p gs
  change piece q i = (top n (n-k)).region at hcap
  have hq := oriented_partitions hp gs
  have hqc := oriented_noncongruent hnc gs
  have hdq := (oriented_defect p gs).trans hd
  obtain ⟨σ,a,b,t,h,u,h₀,h₁,h₂⟩ := hT
  simp only [complement_region] at h₀ h₁ h₂
  cases a
  · exact pell_first_x (t := t) (h := h) hn hk hkn hq hdq hcap σ b u
      (by cases u <;> exact h₀) (by cases u <;> exact h₁) (by cases u <;> exact h₂)
  · have ht : -n ≤ t ∧ t ≤ k := by
      cases u
      · change piece q (i.succAbove (σ 0)) = _ ∩ Axis.lower .y t at h₀
        change piece q (i.succAbove (σ 1)) = _ ∩ Axis.upper .y t ∩ _ at h₁
        exact ⟨(cut_lower_limit hq .y (by rw [h₀])).le,
          (cut_upper_limit hq .y (by rw [h₁]; exact Set.inter_subset_left)).le⟩
      · change piece q (i.succAbove (σ 0)) = _ ∩ Axis.upper .y t at h₀
        change piece q (i.succAbove (σ 1)) = _ ∩ Axis.lower .y t ∩ _ at h₁
        exact ⟨(cut_lower_limit hq .y (by rw [h₁]; exact Set.inter_subset_left)).le,
          (cut_upper_limit hq .y (by rw [h₀])).le⟩
    exact hq.pell_of_horizontal_isolating_cut (by omega) hk hkn ht.1 ht.2 hqc hdq
      (Fin.ne_succAbove i (σ 0)) hcap u (by cases u <;> exact h₀)
  · let g := Symmetry.mirror
    let q' := D5.S3.Geometry.Polygons.Roldan.FourPiece.mapped g q
    have cap' : piece q' i = (top n (n-k)).region := by
      rw [show piece q' i = g.plane '' piece q i from mapped_piece g q i, hcap,
        ← upper_cap_region (by omega), Set.image_inter g.plane.injective,
        image_eq_of_mem _ (g.mem_hex n)]
      exact congrArg ((hex n).region ∩ ·) (image_eq_of_mem _ (g.mem_half .y k true))
    have comp' : g.plane '' (capComplement n k).region = (capComplement n k).region := by
      rw [capComplement_region hkn.le, Set.image_inter g.plane.injective,
        image_eq_of_mem _ (g.mem_hex n)]
      exact congrArg ((hex n).region ∩ ·) (image_eq_of_mem _ (g.mem_half .y k false))
    have mapSide (A : Axis) (T : ℤ) (U : Bool) :
        g.plane '' side A T U = side (g.axis A) (g.level A T) (g.side A U) :=
      image_eq_of_mem _ (g.mem_half A T U)
    have H₀ : piece q' (i.succAbove (σ 0)) = (capComplement n k).region ∩ side .x (-t) (!u) := by
      have E : piece q (i.succAbove (σ 0)) = (capComplement n k).region ∩ side .sum t u := by cases u <;> exact h₀
      rw [show piece q' (i.succAbove (σ 0)) = g.plane '' piece q (i.succAbove (σ 0)) from
        mapped_piece g q _, E, Set.image_inter g.plane.injective, comp', mapSide]
      cases u <;> rfl
    have mapOther (j : Fin 3) (B : Bool)
        (E : piece q (i.succAbove (σ j)) =
          (capComplement n k).region ∩ side .sum t (!u) ∩ side b h B) :
        piece q' (i.succAbove (σ j)) =
          (capComplement n k).region ∩ side .x (-t) u ∩ side (g.axis b) (g.level b h) (g.side b B) := by
      rw [show piece q' (i.succAbove (σ j)) = g.plane '' piece q (i.succAbove (σ j)) from
        mapped_piece g q _, E, Set.image_inter g.plane.injective, Set.image_inter g.plane.injective,
        comp', mapSide, mapSide]
      cases u <;> rfl
    have H₁ := mapOther 1 false (by cases u <;> exact h₁)
    have H₂ := mapOther 2 true (by cases u <;> exact h₂)
    have hp' := hq.mapped g
    have hd' := (mapped_defect g q).trans hdq
    let τ : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans σ
    have e₀ : τ 0 = σ 0 := congrArg σ (by decide : Equiv.swap (1 : Fin 3) 2 0 = 0)
    have e₁ : τ 1 = σ 2 := congrArg σ (by decide : Equiv.swap (1 : Fin 3) 2 1 = 2)
    have e₂ : τ 2 = σ 1 := congrArg σ (by decide : Equiv.swap (1 : Fin 3) 2 2 = 1)
    cases b
    · exact pell_first_x hn hk hkn hp' hd' cap' τ .sum (!u)
        (by rw [e₀]; cases u <;> exact H₀) (by rw [e₁]; cases u <;> exact H₂) (by rw [e₂]; cases u <;> exact H₁)
    · exact pell_first_x hn hk hkn hp' hd' cap' σ .y (!u)
        (by cases u <;> exact H₀) (by cases u <;> exact H₁) (by cases u <;> exact H₂)
    · exact pell_first_x hn hk hkn hp' hd' cap' τ .x (!u)
        (by rw [e₀]; cases u <;> exact H₀) (by rw [e₁]; cases u <;> exact H₂) (by rw [e₂]; cases u <;> exact H₁)

end D5.S3.Geometry.Polygons.Roldan.FourPiece
