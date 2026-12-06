/- GID: D5/S3/Weil/Separator/NCellPrimeLocalization
   generality: I
   mirror-B: D5/B/S3/Weil/Separator/NCellPrimeLocalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Localize the native Weil prime term of an arbitrary finite logarithmic cell comb. -/

import D5.S3.Weil.Separator.SparsePrimeLocalization

/-! A dimension-dependent width confines every integer logarithmic sample to a dyadic shift. -/

namespace D5.S3.Weil.Separator.NCellPrimeLocalization

open MeasureTheory Set
open D5.S3.Weil.TestFunctions D5.S3.Weil.PrimePoleTerms
open D5.S3.Weil.Separator.SparsePrimeLocalization (log_nat_step_lower)
open scoped ComplexConjugate

noncomputable section

/-- A centered comb of `N` closed cells spaced by `log 2`. -/
def nCellSupport (N : ℕ) (ε : ℝ) : Set ℝ :=
  ⋃ j : Fin N, Icc (((j.val : ℝ) - ((N - 1 : ℕ) : ℝ) / 2) * Real.log 2 - ε)
    (((j.val : ℝ) - ((N - 1 : ℕ) : ℝ) / 2) * Real.log 2 + ε)

/-- The positive dyadic shifts attainable by differences of `N` cell indices. -/
def dyadicAddresses (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N - 1)).image (fun k => 2 ^ k)

/-- Overlapping cells at an integer logarithm force an exact dyadic address. -/
theorem dyadic_of_n_cell_support {N : ℕ} {ε : ℝ}
    (hε : 2 * ε < 1 / (((2 ^ (N - 1) : ℕ) : ℝ) + 1))
    {x : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hx : x ∈ nCellSupport N ε) (hy : x - Real.log n ∈ nCellSupport N ε) :
    n ∈ dyadicAddresses N := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  have hM : (1 : ℝ) ≤ ((2 ^ (N - 1) : ℕ) : ℝ) := by
    exact_mod_cast (one_le_pow_of_le (by norm_num : (1 : ℕ) ≤ 2) (N - 1))
  have hfrac : 1 / (((2 ^ (N - 1) : ℕ) : ℝ) + 1) ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hwidth : 2 * ε < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogpos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hji : j.val < i.val := by
    by_contra h
    have hij : (i.val : ℝ) ≤ j.val := by exact_mod_cast (by omega : i.val ≤ j.val)
    have hmul := mul_le_mul_of_nonneg_right hij hlogpos.le
    rcases hi with ⟨hi₁, hi₂⟩
    rcases hj with ⟨hj₁, hj₂⟩
    linarith
  let k := i.val - j.val
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkN : k ≤ N - 1 := by have := i.isLt; dsimp [k]; omega
  have hcast : (k : ℝ) = (i.val : ℝ) - j.val := by
    dsimp [k]
    exact Nat.cast_sub (Nat.le_of_lt hji)
  have hp : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hnear : |Real.log n - Real.log ((2 ^ k : ℕ) : ℝ)| <
      1 / (((2 ^ (N - 1) : ℕ) : ℝ) + 1) := by
    rw [hp, hcast, abs_lt]
    rcases hi with ⟨hi₁, hi₂⟩
    rcases hj with ⟨hj₁, hj₂⟩
    constructor <;> linarith
  have hpow : (2 ^ k : ℕ) ≤ 2 ^ (N - 1) :=
    pow_le_pow_right' (by norm_num) hkN
  have heq : n = 2 ^ k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep := log_nat_step_lower (by omega : 0 < n) hlt
      have hsmall : (n : ℝ) + 1 ≤ ((2 ^ (N - 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n + 1 ≤ 2 ^ (N - 1) + 1 by omega)
      have hsep := one_div_le_one_div_of_le
        (by positivity : (0 : ℝ) < (n : ℝ) + 1) hsmall
      linarith [neg_le_abs (Real.log n - Real.log ((2 ^ k : ℕ) : ℝ))]
    · have hstep := log_nat_step_lower (by positivity : 0 < (2 ^ k : ℕ)) hgt
      have hsmall : ((2 ^ k : ℕ) : ℝ) + 1 ≤ ((2 ^ (N - 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.add_le_add_right hpow 1)
      have hsep := one_div_le_one_div_of_le
        (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) + 1) hsmall
      linarith [le_abs_self (Real.log n - Real.log ((2 ^ k : ℕ) : ℝ))]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkN⟩, heq.symm⟩

private theorem square_log_eq_zero (f : WeilTestFunction) {N : ℕ} {ε : ℝ}
    (hε : 2 * ε < 1 / (((2 ^ (N - 1) : ℕ) : ℝ) + 1))
    (hs : tsupport (f : ℝ → ℂ) ⊆ nCellSupport N ε)
    (n : ℕ) (hn : 2 ≤ n) (hout : n ∉ dyadicAddresses N) :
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
  exact (hout (dyadic_of_n_cell_support hε hn hxmem hymem)).elim

/-- The original infinite prime term equals its finite sum over the dyadic addresses. -/
theorem prime_term_eq_dyadic_addresses (f : WeilTestFunction) {N : ℕ} {ε : ℝ}
    (hε : 2 * ε < 1 / (((2 ^ (N - 1) : ℕ) : ℝ) + 1))
    (hs : tsupport (f : ℝ → ℂ) ⊆ nCellSupport N ε) :
    primeTerm (convolutionSquare f) =
      ∑ n ∈ dyadicAddresses N, primeSummand (convolutionSquare f) n := by
  unfold primeTerm
  apply tsum_eq_sum
  intro n hn
  by_cases hn2 : 2 ≤ n
  · have hz := square_log_eq_zero f hε hs n hn2 hn
    simp only [primeSummand, convolutionSquare_even, hz, add_zero, mul_zero]
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl <;> simp [primeSummand]

#print axioms dyadic_of_n_cell_support
#print axioms prime_term_eq_dyadic_addresses

end
end D5.S3.Weil.Separator.NCellPrimeLocalization
