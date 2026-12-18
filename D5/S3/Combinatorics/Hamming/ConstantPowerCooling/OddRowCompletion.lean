/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddRowCompletion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/OddRowCompletion
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Point multiplicities determine at most one additional biplane row. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OddMultiplicity
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.QuotientColumns

/-! Single-row completion from Research 23, comment 7840768349. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {W : Type*} [DecidableEq W]

theorem odd_insert_iff (S : Finset (Finset W)) (X : Finset W) (fresh : X ∉ S) :
    OddUses (insert X S) ↔
      ∀ A ∈ S, ∀ x ∈ A, (x ∈ X ↔ ((S.filter fun B => x ∈ B).card : ZMod 2) = 0) := by
  have update (x : W) :
      (((insert X S).filter fun B => x ∈ B).card : ZMod 2) =
        ((S.filter fun B => x ∈ B).card : ZMod 2) + if x ∈ X then 1 else 0 := by
    by_cases h : x ∈ X <;> simp [filter_insert, h, fresh]
  have test : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  constructor
  · intro h A ha x hx
    have e := h A (mem_insert_of_mem ha) x hx
    rw [update] at e
    by_cases m : x ∈ X
    · rw [ite_eq_left m] at e
      exact iff_of_true m (add_right_cancel (e.trans (zero_add _).symm))
    · rw [ite_eq_right m,add_zero] at e
      simp [m,e]
  · intro h A ha x hx
    rw [update]
    by_cases used : ∃ B ∈ S, x ∈ B
    · obtain ⟨B,hb,xb⟩ := used
      have e := h B hb x xb
      by_cases m : x ∈ X
      · simp [m,e.mp m]
      · rw [ite_eq_right m, add_zero]
        exact test _ (mt e.mpr m)
    · have empty : (S.filter fun B => x ∈ B) = ∅ :=
        filter_eq_empty_iff.mpr (fun B hb xb => used ⟨B,hb,xb⟩)
      have m : x ∈ X := by
        rcases mem_insert.mp ha with rfl | a
        · exact hx
        · exact (used ⟨A,a,hx⟩).elim
      simp [empty,m]

theorem odd_completion_unique (P : Finset W) (R S : Finset (Finset W))
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (incl : S ⊆ R) (nonempty : S.Nonempty)
    (X Y : Finset W) (xr : X ∈ R) (yr : Y ∈ R) (xs : X ∉ S) (ys : Y ∉ S)
    (ox : OddUses (insert X S)) (oy : OddUses (insert Y S)) : X = Y := by
  obtain ⟨A,ha⟩ := nonempty
  have ax : A ≠ X := fun e => xs (e ▸ ha)
  have ay : A ≠ Y := fun e => ys (e ▸ ha)
  have agree (x : W) (hx : x ∈ A) : x ∈ X ↔ x ∈ Y :=
    ((odd_insert_iff S X xs).mp ox A ha x hx).trans
      ((odd_insert_iff S Y ys).mp oy A ha x hx).symm
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp (pair A (incl ha) X xr ax)
  have hu : u ∈ A ∩ X := by simp [eq]
  have hv : v ∈ A ∩ X := by simp [eq]
  obtain ⟨au,xu⟩ := mem_inter.mp hu
  obtain ⟨av,xv⟩ := mem_inter.mp hv
  have col := (quotient_columns P R np nr sub size pair).2 u (sub A (incl ha) au)
    v (sub A (incl ha) av) (Ne.symm uv)
  have both : ({A,X} : Finset (Finset W)) = R.filter fun B => u ∈ B ∧ v ∈ B := by
    apply eq_of_subset_of_card_le
    · intro B hb
      simp only [mem_insert,mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact mem_filter.mpr ⟨incl ha,au,av⟩
      · exact mem_filter.mpr ⟨xr,xu,xv⟩
    · simp [col,ax]
  have hy : Y ∈ R.filter fun B => u ∈ B ∧ v ∈ B :=
    mem_filter.mpr ⟨yr,(agree u au).mp xu,(agree v av).mp xv⟩
  rw [← both, mem_insert, mem_singleton] at hy
  exact (hy.resolve_left (Ne.symm ay)).symm

end CPECCBridge.Biplane
