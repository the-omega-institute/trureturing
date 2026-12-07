/- GID: D5/S1/Words/DoubleOccurrence/Arithmetic
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/Arithmetic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The explicit binomial sum equals the conjectured cubic at every size at least three. -/

import D5.S1.Words.DoubleOccurrence.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace DoubleOccurrence.FiniteCount

theorem ways_choose (n b l : ℕ) (hb : b < n) (hl : 0 < l) :
    ways n b l = (n - b - 1).choose (l - 1) := by
  unfold ways
  split
  · rename_i h
    rw [Nat.multichoose_eq, ← Nat.choose_symm (show n - (b + l) ≤ l + (n - (b + l)) - 1 by omega)]
    congr 1 <;> omega
  · rename_i h
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def explicitCount (n : ℕ) : ℕ :=
      (ways n 2 0 + 8 * ways n 2 1 + 10 * ways n 2 2) +
      (4 * ways n 3 0 + 32 * ways n 3 1 + 56 * ways n 3 2 + 28 * ways n 3 3) +
      (4 * ways n 4 0 + 24 * ways n 4 1 + 50 * ways n 4 2 + 44 * ways n 4 3 +
        14 * ways n 4 4)

private theorem choose_two_poly (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private theorem choose_three_poly (k : ℕ) :
    6 * k.choose 3 + 3 * k ^ 2 = k ^ 3 + 2 * k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    have h := choose_two_poly k
    nlinarith

private theorem total_shift (k : ℕ) :
    explicitCount (k + 5) = 140 + 144 * k + 72 * k.choose 2 + 14 * k.choose 3 := by
  unfold explicitCount
  have way (b l : ℕ) (hb : b ≤ 4) (hl : 0 < l) :
      ways (k + 5) b l = (k + 5 - b - 1).choose (l - 1) :=
    ways_choose _ _ _ (by omega) hl
  have zero (b : ℕ) (h : b ≤ 4) : ways (k + 5) b 0 = 0 := by
    unfold ways
    rw [ite_eq_left (by omega)]
    have h' : k + 5 - (b + 0) = (k + 4 - b) + 1 := by omega
    rw [h', Nat.multichoose_zero_succ]
  simp only [zero 2 (by decide), zero 3 (by decide), zero 4 (by decide),
    way 2 1 (by decide) (by decide), way 2 2 (by decide) (by decide),
    way 3 1 (by decide) (by decide), way 3 2 (by decide) (by decide),
    way 3 3 (by decide) (by decide), way 4 1 (by decide) (by decide),
    way 4 2 (by decide) (by decide), way 4 3 (by decide) (by decide),
    way 4 4 (by decide) (by decide)]
  simp only [show k + 5 - 2 - 1 = k + 2 by omega,
    show k + 5 - 3 - 1 = k + 1 by omega, show k + 5 - 4 - 1 = k by omega]
  norm_num [Nat.choose_one_right, Nat.choose_zero_right, Nat.choose_succ_succ]
  ring

theorem explicitCount_formula (n : ℕ) (hn : 3 ≤ n) :
    explicitCount n = (7 * n ^ 3 - 18 * n ^ 2 - 7 * n + 30) / 3 := by
  rcases (show n = 3 ∨ n = 4 ∨ ∃ k, n = k + 5 by
      by_cases h3 : n = 3
      · exact Or.inl h3
      by_cases h4 : n = 4
      · exact Or.inr (Or.inl h4)
      exact Or.inr (Or.inr ⟨n - 5, by omega⟩)) with rfl | rfl | ⟨k, rfl⟩
  · unfold explicitCount
    norm_num [ways, Nat.multichoose_succ_succ, Nat.multichoose_zero_succ]
  · unfold explicitCount
    norm_num [ways, Nat.multichoose_succ_succ, Nat.multichoose_zero_succ]
  · have h₂ := choose_two_poly k
    have h₃ := choose_three_poly k
    have hcalc : 3 * explicitCount (k + 5) + 18 * (k + 5) ^ 2 + 7 * (k + 5) =
        7 * (k + 5) ^ 3 + 30 := by
      rw [total_shift]
      nlinarith
    have hnonneg : 18 * (k + 5) ^ 2 + 7 * (k + 5) ≤ 7 * (k + 5) ^ 3 := by
      nlinarith [Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3)]
    omega

end DoubleOccurrence.FiniteCount
