/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/UnusedRecovery
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/UnusedRecovery
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Unused points recover odd-use subfamilies of orthogonal row systems. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OddMultiplicity

/-! Recovery from Research 23, comment 7817716419. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {W : Type*} [DecidableEq W]

theorem unused_parity (R S : Finset (Finset W)) (sub : S ⊆ R)
    (size : ∀ A ∈ R, (A.card : ZMod 2) = 1)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → ((A ∩ B).card : ZMod 2) = 0)
    (odd : OddUses S) (A : Finset W) (ha : A ∈ R) :
    ((A \ S.biUnion id).card : ZMod 2) = if A ∈ S then 0 else 1 := by
  have used : ((A ∩ S.biUnion id).card : ZMod 2) = if A ∈ S then 1 else 0 := by
    calc
      _ = ∑ x ∈ A, ∑ B ∈ S, if x ∈ B then (1 : ZMod 2) else 0 := by
        have indicator : ((A ∩ S.biUnion id).card : ZMod 2) =
            ∑ x ∈ A, if x ∈ S.biUnion id then (1 : ZMod 2) else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
        rw [indicator]
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        by_cases h : x ∈ S.biUnion id
        · rw [ite_eq_left h]
          obtain ⟨B,hB,hx⟩ := mem_biUnion.mp h
          exact (odd B hB x hx).symm
        · have empty : (S.filter fun B => x ∈ B) = ∅ :=
            filter_eq_empty_iff.mpr (fun B hB hx => h (mem_biUnion.mpr ⟨B,hB,hx⟩))
          rw [ite_eq_right h, empty]
          simp
      _ = ∑ B ∈ S, if B = A then (1 : ZMod 2) else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro B hb
        rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
        by_cases e : B = A
        · subst B
          simpa using size A ha
        · rw [ite_eq_right e, pair A ha B (sub hb) (Ne.symm e)]
      _ = _ := by simp
  have total := congrArg (fun n : ℕ => (n : ZMod 2)) (card_sdiff_add_card_inter A (S.biUnion id))
  rw [Nat.cast_add, used, size A ha] at total
  by_cases h : A ∈ S
  · rw [ite_eq_left h] at total ⊢
    exact add_right_cancel (total.trans (zero_add _).symm)
  · rw [ite_eq_right h, add_zero] at total
    rw [ite_eq_right h]
    exact total

theorem unused_recovery (R S : Finset (Finset W)) (sub : S ⊆ R)
    (size : ∀ A ∈ R, (A.card : ZMod 2) = 1)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → ((A ∩ B).card : ZMod 2) = 0)
    (odd : OddUses S) :
    R.filter (fun A => A ⊆ S.biUnion id) = S := by
  ext A
  rw [mem_filter]
  constructor
  · rintro ⟨ha,incl⟩
    by_contra bad
    have h := unused_parity R S sub size pair odd A ha
    rw [sdiff_eq_empty_iff_subset.mpr incl, ite_eq_right bad] at h
    simp at h
  · intro ha
    exact ⟨sub ha, fun x hx => mem_biUnion.mpr ⟨A,ha,hx⟩⟩

end CPECCBridge.Biplane
