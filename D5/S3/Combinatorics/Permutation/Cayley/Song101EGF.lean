/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song101EGF
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song101EGF
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-grade and bivariate formal exponential generating functions for 1111 avoidance. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.Song101Blocks
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace D5.S3.Combinatorics.Permutation.Cayley.Song101EGF

open Finset PowerSeries
open MaximumAvoidanceRefutation Song1011111 Song101Blocks
set_option autoImplicit false

/-- The EGF for a single nonempty block of at most three positions. -/
public noncomputable def blockSeries : PowerSeries ℚ :=
  ∑ s : Fin 3, C ((↑(s.val+1).factorial : ℚ)⁻¹) * X^(s.val+1)

public theorem blockSeries_explicit :
    blockSeries = X + C (1/2 : ℚ) * X^2 + C (1/6 : ℚ) * X^3 := by
  norm_num [blockSeries, Fin.sum_univ_succ, add_assoc, div_eq_mul_inv, Nat.factorial_succ]
  rw [← map_mul]
  norm_num

/-- The EGF at a fixed exact maximum, with length as the exponential variable. -/
public noncomputable def countEGF (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (rankAvoiderCount n k pattern1111 : ℚ) / (n.factorial : ℚ)

private theorem sum_min_eq_three (n : ℕ) (f : ℕ → ℕ) :
    (∑ s : Fin (min n 3), n.choose (s.val+1) * f (n-(s.val+1))) =
    ∑ s : Fin 3, n.choose (s.val+1) * f (n-(s.val+1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun s => n.choose (s+1) * f (n-(s+1))),
    Fin.sum_univ_eq_sum_range (fun s => n.choose (s+1) * f (n-(s+1)))]
  apply sum_subset (range_subset_range.mpr (min_le_right n 3))
  intro s h3 hn
  have hs : s < 3 := mem_range.mp h3
  have hs' : ¬ s < min n 3 := fun h => hn (mem_range.mpr h)
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

private theorem normalized_choose {n s : ℕ} (hs : s ≤ n) (a : ℕ) :
    (n.choose s : ℚ) * a / (n.factorial : ℚ) =
      (s.factorial : ℚ)⁻¹ * ((a : ℚ) / ((n-s).factorial : ℚ)) := by
  have hfac : (n.choose s : ℚ) * (s.factorial : ℚ) * ((n-s).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hs
  have hc : (n.choose s : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs).ne'
  have hd : (s.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have he : ((n-s).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-s)
  rw [← hfac]
  field_simp

theorem countEGF_succ (k : ℕ) : countEGF (k+1) = blockSeries * countEGF k := by
  ext n
  simp only [countEGF, blockSeries, coeff_mk, sum_mul, map_sum, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul']
  rw [rankAvoiderCount_1111_succ,
    sum_min_eq_three n (fun d => rankAvoiderCount d k pattern1111), Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro s _
  simp only [Nat.cast_mul, ← div_eq_mul_inv]
  by_cases hs : s.val+1 ≤ n
  · rw [ite_eq_left hs]
    exact normalized_choose hs _
  · rw [ite_eq_right hs, mul_zero, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hs)]
    simp

theorem countEGF_zero : countEGF 0 = 1 := by
  ext n
  rw [countEGF, coeff_mk, rankAvoiderCount_1111_zero, coeff_one]
  by_cases hn : n = 0
  · subst n
    simp
  · simp [hn]

/-- Fixed-maximum `1111` EGF obtained from the native graded recurrence. -/
public theorem countEGF_eq_pow (k : ℕ) : countEGF k = blockSeries^k := by
  induction k with
  | zero => simpa using countEGF_zero
  | succ k ih => rw [countEGF_succ, ih, pow_succ']

public theorem rankAvoiderCount_1111_coeff (n k : ℕ) :
    (rankAvoiderCount n k pattern1111 : ℚ) =
      (n.factorial : ℚ) * coeff n ((X + C (1/2 : ℚ) * X^2 + C (1/6 : ℚ) * X^3)^k) := by
  have h := congrArg (coeff n) (countEGF_eq_pow k)
  rw [countEGF, coeff_mk, blockSeries_explicit] at h
  rw [mul_comm]
  apply (div_eq_iff ?_).1 h
  exact_mod_cast Nat.factorial_ne_zero n

/-- The outer formal variable records exact maximum and the inner one records length. -/
public noncomputable def bivariateEGF : PowerSeries (PowerSeries ℚ) := PowerSeries.mk countEGF

/-- The exact-maximum series is the inverse of `1 - u (x + x^2/2 + x^3/6)`. -/
public theorem bivariateEGF_mul_denominator :
    bivariateEGF * (1 - C blockSeries * X) = 1 := by
  apply PowerSeries.ext
  intro k
  have h (T : PowerSeries (PowerSeries ℚ)) :
      coeff k (T * X) = if 1 ≤ k then coeff (k-1) T else 0 := by
    simpa only [pow_one] using coeff_mul_X_pow' T 1 k
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, h, coeff_one]
  cases k with
  | zero => simp [bivariateEGF, countEGF_zero]
  | succ k => simp [bivariateEGF, coeff_mul_C, countEGF_succ, mul_comm]

end D5.S3.Combinatorics.Permutation.Cayley.Song101EGF
