/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ThresholdWitness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ThresholdWitness
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Truncated weights bound threshold witnesses in a linear family. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! Threshold counts from residual weight in disjoint punctured blocks. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V : Type*} [DecidableEq V]

private theorem truncated_sum (A : Finset V) (p : V → ℕ) (c : ℕ)
    (big : c ≤ ∑ x ∈ A, p x) : c ≤ ∑ x ∈ A, min c (p x) := by
  by_cases h : ∀ x ∈ A, p x ≤ c
  · exact big.trans (sum_le_sum fun x hx => le_min (h x hx) le_rfl)
  push Not at h
  obtain ⟨x, hx, gt⟩ := h
  have term := single_le_sum (f := fun y => min c (p y)) (fun _ _ => Nat.zero_le _) hx
  exact (le_min le_rfl gt.le).trans term

theorem threshold_witness_bound (H D : Finset V) (S : Finset (Finset V))
    (p r : V → ℕ) (c : ℕ) (pos : 0 < c)
    (inside : ∀ A ∈ S, A ⊆ H)
    (linear : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1)
    (special : ∀ A ∈ S, (A ∩ D).card ≤ 1)
    (rep : ∀ x ∈ H, (S.filter fun A => x ∈ A).card ≤ r x)
    (heavy : ∀ A ∈ S, c ≤ ∑ x ∈ A, p x) :
    S.card ≤ (∑ x ∈ H, min c (p x) *
      (if p x < c then min (r x)
        ((∑ y ∈ (if x ∈ D then H \ D else H.erase x), p y) / (c - p x))
      else r x)) / c := by
  have cap (x : V) (hx : x ∈ H) :
      (S.filter fun A => x ∈ A).card ≤
        if p x < c then min (r x)
          ((∑ y ∈ (if x ∈ D then H \ D else H.erase x), p y) / (c - p x))
        else r x := by
    split
    · rename_i lt
      refine le_min (rep x hx) ?_
      let T := S.filter fun A => x ∈ A
      have sep : Set.PairwiseDisjoint (↑T : Set (Finset V)) (fun A => A.erase x) := by
        intro A ha B hb ne
        obtain ⟨a, xa⟩ := mem_filter.mp ha
        obtain ⟨b, xb⟩ := mem_filter.mp hb
        apply disjoint_left.mpr
        intro y ya yb
        exact (mem_erase.mp ya).1 (card_le_one.mp (linear A a B b ne) y
          (mem_inter.mpr ⟨(mem_erase.mp ya).2, (mem_erase.mp yb).2⟩)
          x (mem_inter.mpr ⟨xa, xb⟩))
      have sub : T.biUnion (fun A => A.erase x) ⊆
          (if x ∈ D then H \ D else H.erase x) := by
        intro y hy
        obtain ⟨A, ha, ya⟩ := mem_biUnion.mp hy
        obtain ⟨a, xa⟩ := mem_filter.mp ha
        obtain ⟨ne, ay⟩ := mem_erase.mp ya
        split
        · rename_i xd
          exact mem_sdiff.mpr ⟨inside A a ay, fun yd => ne (card_le_one.mp (special A a)
            y (mem_inter.mpr ⟨ay, yd⟩) x (mem_inter.mpr ⟨xa, xd⟩))⟩
        exact mem_erase.mpr ⟨ne, inside A a ay⟩
      apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt lt)).mpr
      calc
        T.card * (c - p x) = ∑ _A ∈ T, (c - p x) := by simp
        _ ≤ ∑ A ∈ T, ∑ y ∈ A.erase x, p y := by
          apply sum_le_sum
          intro A ha
          obtain ⟨a, xa⟩ := mem_filter.mp ha
          have := heavy A a
          have := sum_erase_add _ p xa
          omega
        _ = ∑ y ∈ T.biUnion (fun A => A.erase x), p y := (sum_biUnion sep).symm
        _ ≤ _ := sum_le_sum_of_subset sub
    exact rep x hx
  apply (Nat.le_div_iff_mul_le pos).mpr
  calc
    S.card * c = ∑ _A ∈ S, c := by simp
    _ ≤ ∑ A ∈ S, ∑ x ∈ A, min c (p x) :=
      sum_le_sum fun A h => truncated_sum A p c (heavy A h)
    _ = ∑ A ∈ S, ∑ x ∈ H, if x ∈ A then min c (p x) else 0 := by
      apply sum_congr rfl
      intro A ha
      rw [← sum_filter]
      have eq : H.filter (fun x => x ∈ A) = A := by
        ext x
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨inside A ha h, h⟩⟩
      rw [eq]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro x hx
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (cap x hx)

end CPECCBridge
