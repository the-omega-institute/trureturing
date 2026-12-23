/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SupportGap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/SupportGap
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Every degree costs at least three times its size in a square-free support. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorFactors

/-! Exterior incidence from Research 23, comment 7894994809. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

universe u

variable {W Y : Type u} [DecidableEq W] [DecidableEq Y]

def activeSupport (S : Finset W) (N : W → Finset Y) : Prop :=
  (∀ x ∈ S, 2 ≤ (N x).card) ∧
  (∀ x ∈ S, ∀ y ∈ N x, ∃ z ∈ S.erase x, y ∈ N z) ∧
  ∀ x ∈ S, ∀ z ∈ S.erase x, (N x ∩ N z).card ≤ 1

def supportBounds (S : Finset W) (N : W → Finset Y) (n : ℕ) : Prop :=
  let e := ∑ x ∈ S, (N x).card
  2 * n ≤ e ∧
  (∀ x ∈ S, (N x).card + 1 ≤ n ∧ 3 * (N x).card ≤ e) ∧
  (e < 9 → (e = 0 ∨ e = 6 ∨ e = 8) ∧ ∀ x ∈ S, (N x).card = 2) ∧
  ∀ s : ℕ, s + e = 21 → s ≤ 12 ∨ s = 13 ∨ s = 15 ∨ s = 21

theorem support_gap (S : Finset W) (N : W → Finset Y) (n : ℕ)
    (h : activeSupport S N) (hn : S.card = n) : supportBounds S N n := by
  obtain ⟨deg,other,thin⟩ := h
  let e := ∑ x ∈ S, (N x).card
  have lower (T : Finset W) (ts : T ⊆ S) :
      2 * T.card ≤ ∑ x ∈ T, (N x).card := by
    have b := sum_le_sum (s := T) (f := fun _ => 2) (g := fun x => (N x).card)
      (fun x hx => deg x (ts hx))
    rwa [sum_const,smul_eq_mul,mul_comm] at b
  have branch (x) (hx : x ∈ S) : (N x).card + 1 ≤ n ∧ 3 * (N x).card ≤ e := by
    choose f hf using other x hx
    have le : (N x).card ≤ (S.erase x).card := by
      apply card_le_card_of_injOn (fun y => if h : y ∈ N x then f y h else x)
      · intro y hy
        change y ∈ N x at hy
        dsimp only
        rw [dite_eq_left hy]
        exact (hf y hy).1
      · intro y hy z hz eq
        change y ∈ N x at hy
        change z ∈ N x at hz
        dsimp only at eq
        rw [dite_eq_left hy,dite_eq_left hz] at eq
        exact card_le_one.mp (thin x hx _ (hf z hz).1) y
          (mem_inter.mpr ⟨hy,eq ▸ (hf y hy).2⟩) z (mem_inter.mpr ⟨hz,(hf z hz).2⟩)
    have b := lower (S.erase x) (erase_subset _ _)
    have t : (∑ z ∈ S.erase x, (N z).card) + (N x).card = e :=
      sum_erase_add _ _ hx
    have a := card_erase_add_one hx
    omega
  have small (lt : e < 9) :
      (e = 0 ∨ e = 6 ∨ e = 8) ∧ ∀ x ∈ S, (N x).card = 2 := by
    have two (x) (hx : x ∈ S) : (N x).card = 2 := by
      have := (branch x hx).2
      have := deg x hx
      omega
    refine ⟨?_,two⟩
    have total : e = S.card * 2 := by
      unfold e
      rw [sum_congr rfl (g := fun _ => 2) two,sum_const,smul_eq_mul]
    rcases S.eq_empty_or_nonempty with emp | ⟨x,hx⟩
    · rw [emp,card_empty] at total
      omega
    · have := (branch x hx).2
      have := two x hx
      omega
  refine ⟨hn ▸ lower S (Subset.refl S),branch,small,?_⟩
  intro s hs
  change s + e = 21 at hs
  by_cases lt : e < 9
  · have := (small lt).1
    omega
  · omega

end CPECCBridge.Biplane
