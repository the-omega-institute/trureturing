/- GID: D5/S3/Combinatorics/Multinomial/UnitValue
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Multinomial/UnitValue
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A natural-list multinomial is one exactly when at most one entry is nonzero. -/

import Mathlib.Data.Nat.Choose.Multinomial

namespace D5.S3.Combinatorics.Multinomial.UnitValue

private theorem sum_zero_iff (l : List Nat) :
    l.sum = 0 ↔ (l.filter (· ≠ 0)).length = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x = 0
    · simp [hx, ih]
    · simp [hx, Nat.add_eq_zero_iff, ih]

theorem result (l : List Nat) :
    l.multinomial = 1 ↔ (l.filter (· ≠ 0)).length ≤ 1 := by
  induction l with
  | nil => decide
  | cons x l ih =>
    have hm (a b : Nat) : a * b = 1 ↔ a = 1 ∧ b = 1 :=
      ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩,
        by rintro ⟨rfl, rfl⟩; rfl⟩
    rw [List.multinomial_cons, hm, Nat.choose_eq_one_iff, ih]
    by_cases hx : x = 0
    · simp [hx]
    · have hs : x + l.sum = x ↔ l.sum = 0 := by omega
      have hf : ((x :: l).filter (· ≠ 0)).length =
          (l.filter (· ≠ 0)).length + 1 := by simp [hx]
      rw [hf]
      simp only [hx, false_or, hs, sum_zero_iff]
      omega

end D5.S3.Combinatorics.Multinomial.UnitValue
