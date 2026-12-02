/- GID: D5/S3/Weil/Separator/SparsePrimeLocalization
   generality: I
   mirror-B: D5/B/S3/Weil/Separator/SparsePrimeLocalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Localize the Weil prime term of five narrow cells to four dyadic shifts. -/

import D5.S3.Weil.PrimePoleTerms
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

/-! Five-cell support isolates the four dyadic samples of the Weil prime functional. -/

namespace D5.S3.Weil.Separator.SparsePrimeLocalization

open MeasureTheory Set
open D5.S3.Weil.TestFunctions D5.S3.Weil.PrimePoleTerms
open scoped ComplexConjugate

noncomputable section

/-- Five cells centered at the multiples from minus two to two of `log 2`. -/
def fiveClusterSupport (ε : ℝ) : Set ℝ :=
  ⋃ j : Fin 5, Icc (((j.val : ℝ) - 2) * Real.log 2 - ε)
    (((j.val : ℝ) - 2) * Real.log 2 + ε)

/-- Distinct positive integer samples have an explicit logarithmic separation. -/
theorem log_nat_step_lower {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    1 / ((a : ℝ) + 1) ≤ Real.log b - Real.log a := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have habR : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hstep := Real.one_sub_inv_le_log_of_pos
    (div_pos (by linarith : (0 : ℝ) < (a : ℝ) + 1) haR)
  rw [Real.log_div (by positivity) (ne_of_gt haR)] at hstep
  have hid : 1 - (((a : ℝ) + 1) / a)⁻¹ = 1 / ((a : ℝ) + 1) := by
    field_simp [ne_of_gt haR, show (a : ℝ) + 1 ≠ 0 by positivity]; ring
  rw [hid] at hstep
  have hmono := Real.log_le_log (by linarith : (0 : ℝ) < (a : ℝ) + 1) habR
  linarith

private theorem nat_eq_of_log_close {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hm16 : m ≤ 16) (hclose : |Real.log n - Real.log m| < 1 / 17) : n = m := by
  rcases lt_trichotomy n m with hlt | heq | hgt
  · have hstep := log_nat_step_lower hn hlt
    have hsmall : (n : ℝ) + 1 ≤ 17 := by exact_mod_cast (by omega : n + 1 ≤ 17)
    have hfrac := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) hsmall
    have habs := neg_le_abs (Real.log n - Real.log m)
    linarith
  · exact heq
  · have hstep := log_nat_step_lower hm hgt
    have hsmall : (m : ℝ) + 1 ≤ 17 := by exact_mod_cast (by omega : m + 1 ≤ 17)
    have hfrac := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) hsmall
    have habs := le_abs_self (Real.log n - Real.log m)
    linarith

private theorem dyadic_of_two_cells (ε x : ℝ) (hε : ε < 1 / 34) (n : ℕ)
    (hn : 2 ≤ n) (hx : x ∈ fiveClusterSupport ε)
    (hy : x - Real.log n ∈ fiveClusterSupport ε) : n ∈ ({2, 4, 8, 16} : Finset ℕ) := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  have hlog : 1 / 17 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogpos : 0 < Real.log 2 := by linarith
  have hji : j.val < i.val := by
    by_contra h
    have hij : (i.val : ℝ) ≤ j.val := by exact_mod_cast (by omega : i.val ≤ j.val)
    have hmul := mul_le_mul_of_nonneg_right hij hlogpos.le
    rcases hi with ⟨hi₁, hi₂⟩
    rcases hj with ⟨hj₁, hj₂⟩
    linarith
  let k := i.val - j.val
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk4 : k ≤ 4 := by have := i.isLt; dsimp [k]; omega
  have hcast : (k : ℝ) = (i.val : ℝ) - j.val := by
    dsimp [k]
    exact Nat.cast_sub (Nat.le_of_lt hji)
  have hnear : |Real.log n - (k : ℝ) * Real.log 2| < 1 / 17 := by
    rw [hcast, abs_lt]
    rcases hi with ⟨hi₁, hi₂⟩
    rcases hj with ⟨hj₁, hj₂⟩
    constructor <;> linarith
  have hp : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hm : 0 < 2 ^ k := by positivity
  have hm16 : 2 ^ k ≤ 16 := by
    interval_cases k <;> norm_num
  have heq : n = 2 ^ k := nat_eq_of_log_close (by omega) hm hm16 (by rwa [hp])
  rw [heq]
  interval_cases k <;> norm_num

private theorem square_log_eq_zero (f : WeilTestFunction) (ε : ℝ)
    (hε : ε < 1 / 34) (hs : tsupport (f : ℝ → ℂ) ⊆ fiveClusterSupport ε)
    (n : ℕ) (hn : 2 ≤ n) (hout : n ∉ ({2, 4, 8, 16} : Finset ℕ)) :
    convolutionSquare f (Real.log n) = 0 := by
  rw [convolutionSquare_apply]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases hx : f x = 0
  · simp [hx]
  by_cases hy : f (x - Real.log n) = 0
  · simp [hy]
  have hxmem := hs (subset_tsupport (f : ℝ → ℂ) (Function.mem_support.mpr hx))
  have hymem := hs (subset_tsupport (f : ℝ → ℂ) (Function.mem_support.mpr hy))
  exact (hout (dyadic_of_two_cells ε x hε n hn hxmem hymem)).elim

/-- Every non-dyadic integer contribution vanishes in the original infinite prime term. -/
theorem primeTerm_eq_four_dyadic (f : WeilTestFunction) (ε : ℝ)
    (hε : ε < 1 / 34) (hs : tsupport (f : ℝ → ℂ) ⊆ fiveClusterSupport ε) :
    primeTerm (convolutionSquare f) =
      ∑ n ∈ ({2, 4, 8, 16} : Finset ℕ), primeSummand (convolutionSquare f) n := by
  unfold primeTerm
  apply tsum_eq_sum
  intro n hn
  by_cases hn2 : 2 ≤ n
  · have hz := square_log_eq_zero f ε hε hs n hn2 hn
    simp only [primeSummand, convolutionSquare_even, hz, add_zero, mul_zero]
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl <;> simp [primeSummand]

#print axioms primeTerm_eq_four_dyadic

end
end D5.S3.Weil.Separator.SparsePrimeLocalization
