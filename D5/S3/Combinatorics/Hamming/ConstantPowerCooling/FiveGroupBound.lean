/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveGroupBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveGroupBound
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Weighted pair counting excludes five groups of light neighborhoods. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! Incidence and weighted pair counts for five light neighborhoods. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

private def defect (m : ℕ) := m.choose 2 + 3 - 2 * m

private theorem local_counts (m : ℕ) (hm : m ≤ 5) :
    defect m + 2 * m = m.choose 2 + 3 ∧ m ≤ 3 + defect m ∧
      m.choose 2 ≤ 3 + 3 * defect m := by
  have cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem profiles (a b t E D P : ℕ)
    (count : a + b + t ≤ 5)
    (seven : 0 < b → 2 ≤ E) (eight : 0 < a → 4 ≤ E)
    (bb : 2 ≤ b → 3 ≤ E) (ab : 0 < a → 0 < b → 5 ≤ E) (aa : 2 ≤ a → 7 ≤ E)
    (cap : D + 3 * E + 2 * t ≤ 2 + 4 * a + 2 * b)
    (positive : 10 ≤ 2 * t + 3 * E + D)
    (lower : 7 * a.choose 2 + 5 * a * b + 3 * b.choose 2 ≤ P)
    (upper : P ≤ 3 * E + 3 * (E - 1) * D) : False := by
  have cases : (a = 0 ∧ b = 4 ∧ E = 3 ∧ D ≤ 1) ∨
      (a = 0 ∧ b = 5 ∧ E = 3 ∧ D ≤ 3) ∨
      (a = 0 ∧ b = 5 ∧ E = 4 ∧ D = 0) ∨
      (a = 5 ∧ b = 0 ∧ E = 7 ∧ D ≤ 1) := by omega
  rcases cases with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ |
    ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
  · change 18 ≤ P at lower
    change P ≤ 9 + 6 * D at upper
    omega
  · change 30 ≤ P at lower
    change P ≤ 9 + 6 * D at upper
    omega
  · change 30 ≤ P at lower
    change P ≤ 12 + 9 * D at upper
    omega
  · change 70 ≤ P at lower
    change P ≤ 21 + 18 * D at upper
    omega

theorem five_group_obstruction {V : Type*} (H : Finset V) (m p : V → ℕ)
    (a b t E : ℕ) (count : a + b + t ≤ 5)
    (budget : H.card + E ≤ 14) (weight : ∑ x ∈ H, p x = E)
    (mult : ∀ x ∈ H, m x ≤ 5)
    (spread : ∀ x ∈ H, p x ≤ E - 1)
    (members : 30 + t ≤ (∑ x ∈ H, m x) + 2 * a + b)
    (pairs : ∑ x ∈ H, (m x).choose 2 ≤ 20)
    (labels : 10 ≤ 2 * t + ∑ x ∈ H, if p x = 0 then 0 else m x)
    (seven : 0 < b → 2 ≤ E) (eight : 0 < a → 4 ≤ E)
    (bb : 2 ≤ b → 3 ≤ E) (ab : 0 < a → 0 < b → 5 ≤ E) (aa : 2 ≤ a → 7 ≤ E)
    (shared : 7 * a.choose 2 + 5 * a * b + 3 * b.choose 2 ≤
      ∑ x ∈ H, p x * (m x).choose 2) : False := by
  have eq := sum_congr (s₁ := H) rfl (fun x hx => (local_counts (m x) (mult x hx)).1)
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at eq
  have pos : (∑ x ∈ H, if p x = 0 then 0 else m x) ≤
      ∑ x ∈ H, (3 * p x + defect (m x)) := by
    apply sum_le_sum
    intro x hx
    have := (local_counts (m x) (mult x hx)).2.1
    split <;> omega
  rw [sum_add_distrib, ← mul_sum, weight] at pos
  have upper : (∑ x ∈ H, p x * (m x).choose 2) ≤
      ∑ x ∈ H, (3 * p x + 3 * (E - 1) * defect (m x)) := by
    apply sum_le_sum
    intro x hx
    have h := Nat.mul_le_mul_left (p x) (local_counts (m x) (mult x hx)).2.2
    rw [mul_add, ← mul_assoc, mul_comm (p x) 3] at h
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 3 (spread x hx))) _)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, weight] at upper
  exact profiles a b t E (∑ x ∈ H, defect (m x)) _ count seven eight bb ab aa
    (by omega) (by omega) shared upper

end CPECCBridge
