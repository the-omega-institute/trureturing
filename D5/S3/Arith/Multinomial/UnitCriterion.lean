/- GID: D5/S3/Arith/Multinomial/UnitCriterion
   generality: G
   mirror-B: D5/B/S3/Arith/Multinomial/UnitCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unit multinomials have at most one nonzero position. -/

import Mathlib.Data.Nat.Choose.Multinomial

/-! The unit case of the multinomial coefficient, with positions counted separately. -/

namespace D5.S3.Arith.Multinomial.UnitCriterion

private theorem sum_eq_zero_iff_filter_eq_nil (l : List ℕ) :
    l.sum = 0 ↔ l.filter (· ≠ 0) = [] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a = 0 <;> simp [ha, ih]

/-- A multinomial coefficient is one exactly when at most one position is nonzero. -/
theorem multinomial_eq_one_iff (l : List ℕ) :
    l.multinomial = 1 ↔ (l.filter (· ≠ 0)).length ≤ 1 := by
  induction l with
  | nil => simp [List.multinomial, Finsupp.multinomial]
  | cons a l ih =>
    rw [List.multinomial_cons]
    by_cases ha : a = 0
    · simpa [ha] using ih
    · have hlength : ((a :: l).filter (· ≠ 0)).length =
          (l.filter (· ≠ 0)).length + 1 := by simp [ha]
      rw [hlength]
      constructor
      · intro h
        have hchoose := Nat.choose_eq_one_iff.mp (Nat.eq_one_of_mul_eq_one_right h)
        have hsum : l.sum = 0 := by rcases hchoose with h | h <;> omega
        have hnil := (sum_eq_zero_iff_filter_eq_nil l).mp hsum
        rw [hnil]
        decide
      · intro h
        have hnil : l.filter (· ≠ 0) = [] :=
          List.length_eq_zero_iff.mp (by omega)
        have hsum := (sum_eq_zero_iff_filter_eq_nil l).mpr hnil
        have htail : l.multinomial = 1 := ih.mpr (by rw [hnil]; decide)
        simp [hsum, htail]

example : List ℕ := []
example : ([0, 0] : List ℕ).multinomial = 1 :=
  (multinomial_eq_one_iff _).mpr (by decide)
example : ([1, 1] : List ℕ).multinomial ≠ 1 := by
  intro h
  have hlength := (multinomial_eq_one_iff _).mp h
  norm_num at hlength

end D5.S3.Arith.Multinomial.UnitCriterion
