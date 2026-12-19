/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Odd point multiplicities force even pair counts under binary signing. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SixRowObstruction
import Mathlib.Data.Nat.Choose.Basic

/-! Odd point multiplicities from Research 23, comment 7804513059. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {W : Type*} [DecidableEq W]

def directed (s : Finset W → W → ZMod 2) (A B : Finset W) : ZMod 2 :=
  ∑ x ∈ A, if x ∈ B then s A x else 0

def PairSigning (R : Finset (Finset W)) (s : Finset W → W → ZMod 2) : Prop :=
  ∀ A ∈ R, ∀ B ∈ R, A ≠ B → directed s A B + directed s B A = 1

def OddUses (R : Finset (Finset W)) : Prop :=
  ∀ A ∈ R, ∀ x ∈ A, ((R.filter fun B => x ∈ B).card : ZMod 2) = 1

theorem signing_sum (R : Finset (Finset W)) (s : Finset W → W → ZMod 2)
    (h : PairSigning R s) :
    (∑ A ∈ R, ∑ B ∈ R, directed s A B) =
      (∑ A ∈ R, directed s A A) + (R.card.choose 2 : ZMod 2) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert A R ha ih =>
    have sub : PairSigning R s := fun B hb C hc => h B (mem_insert_of_mem hb) C (mem_insert_of_mem hc)
    have cross : (∑ B ∈ R, directed s A B) + (∑ B ∈ R, directed s B A) = (R.card : ZMod 2) := by
      rw [← sum_add_distrib]
      have e : ∀ B ∈ R, directed s A B + directed s B A = 1 := fun B hb =>
        h A (mem_insert_self _ _) B (mem_insert_of_mem hb) (fun eq => ha (eq.symm ▸ hb))
      rw [sum_congr rfl e]
      simp
    simp only [sum_insert ha, sum_add_distrib, ih sub, card_insert_of_notMem ha,
      Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
    rw [← cross]
    ac_rfl

theorem odd_pair_count (R : Finset (Finset W)) (s : Finset W → W → ZMod 2)
    (h : PairSigning R s) (odd : OddUses R) : (R.card.choose 2 : ZMod 2) = 0 := by
  have row (A : Finset W) (ha : A ∈ R) : (∑ B ∈ R, directed s A B) = directed s A A := by
    unfold directed
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [← sum_filter, sum_const, nsmul_eq_mul, odd A ha x hx, one_mul, if_pos hx]
  have eq := signing_sum R s h
  rw [sum_congr rfl row] at eq
  exact add_left_cancel (eq.symm.trans (add_zero _).symm)

theorem six_seven_obstruction (R : Finset (Finset W)) (n : R.card = 6 ∨ R.card = 7)
    (odd : OddUses R) : ¬ ∃ s, PairSigning R s := by
  rintro ⟨s,h⟩
  have e := odd_pair_count R s h odd
  rcases n with n | n <;> rw [n] at e <;> revert e <;> decide

end CPECCBridge.Biplane
