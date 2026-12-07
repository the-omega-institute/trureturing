/- GID: D5/S1/Recurrence/Periodic/EulerTangentValuation
   generality: I
   mirror-B: D5/B/S1/Recurrence/Periodic/EulerTangentValuation
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The exact dyadic valuation of the odd ordinary Euler up-down numbers. -/

import D5.S1.Recurrence.Periodic.EulerTwoPrimary
import Mathlib.NumberTheory.Bernoulli

/-!
The odd-index Euler up-down numbers are the tangent numbers of Brent and Harvey,
*Fast Computation of Bernoulli, Tangent and Secant Numbers*, §2 and (14),
https://arxiv.org/abs/1108.0286v3, with `k = 2 * n - 1` for their index `n`.
-/

namespace D5.S1.Recurrence.Periodic.EulerTangentValuation

open PowerSeries EulerSignedFrequency EulerUpDownSource
open D5.S1.Recurrence.Residue.QuarticEGFFixedPoint (encode)

/- proof_shape: content; consumers: D5.S1.Recurrence.Periodic.EulerTangentValuation.tangent_valuation_exact.
   escape_witness: the Bernoulli coefficient identity pairs the two rescalings of the
   Bernoulli series with the frozen signed Euler generating identity. -/
private theorem signed_tangent_bernoulli (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * (A 0 k : ℚ) =
      ((2 : ℚ) ^ (k + 1) - 4 ^ (k + 1)) * bernoulli (k + 1) := by
  have hexp₂ : rescale (2 : ℚ) (exp ℚ) = exp ℚ ^ 2 := by
    simpa using (exp_pow_eq_rescale_exp (A := ℚ) 2).symm
  have hexp₄ : rescale (4 : ℚ) (exp ℚ) = exp ℚ ^ 4 := by
    simpa using (exp_pow_eq_rescale_exp (A := ℚ) 4).symm
  have h₂ : rescale (2 : ℚ) (bernoulliPowerSeries ℚ) * (exp ℚ ^ 2 - 1) =
      2 * X := by
    simpa only [map_mul, map_sub, map_one, rescale_X, hexp₂, map_ofNat] using
      congrArg (rescale (2 : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  have h₄ : rescale (4 : ℚ) (bernoulliPowerSeries ℚ) * (exp ℚ ^ 4 - 1) =
      4 * X := by
    simpa only [map_mul, map_sub, map_one, rescale_X, hexp₄, map_ofNat] using
      congrArg (rescale (4 : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  have hEuler : (1 + exp ℚ ^ 2) * F 0 = 2 := by
    simpa only [pow_zero, mul_one, map_ofNat] using generating_identity 0
  have hNonzero : exp ℚ ^ 4 - 1 ≠ 0 := by
    intro h
    rw [← hexp₄] at h
    have hCoeff := congrArg (coeff (R := ℚ) 1) h
    norm_num [coeff_rescale, coeff_exp, coeff_one] at hCoeff
  have hSeries : X * F 0 = rescale (2 : ℚ) (bernoulliPowerSeries ℚ) -
      rescale (4 : ℚ) (bernoulliPowerSeries ℚ) := by
    apply mul_left_cancel₀ hNonzero
    linear_combination X * (exp ℚ ^ 2 - 1) * hEuler - (1 + exp ℚ ^ 2) * h₂ + h₄
  have hCoeff := congrArg (coeff (R := ℚ) (k + 1)) hSeries
  simp only [coeff_succ_X_mul, map_sub, coeff_rescale, F, encode,
    bernoulliPowerSeries, coeff_mk, Algebra.algebraMap_self_apply] at hCoeff
  have hFactorial : (k.factorial : ℚ) ≠ 0 := by positivity
  have hSuccFactorial : ((k + 1).factorial : ℚ) ≠ 0 := by positivity
  calc
    _ = ((A 0 k : ℚ) / k.factorial) * ((k + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℚ) (k.factorial : ℚ),
        ← mul_assoc, div_mul_cancel₀ _ hFactorial, mul_comm]
    _ = _ := by
      rw [hCoeff]
      simp only [sub_mul, mul_assoc, div_mul_cancel₀ _ hSuccFactorial]

/-- The exact `2`-adic valuation at every odd index of the ordinary Euler sequence. -/
/- proof_shape: content
   admission_basis: escape-witness. The signed Bernoulli coefficient identity supplies
   the product equality whose two sides have the required valuations. -/
theorem tangent_valuation_exact (k : ℕ) (hk : Odd k) :
    padicValNat 2 (E k) = k - padicValNat 2 (k + 1) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨s, hs⟩ := hk
  have hEvenIndex : k + 1 = 2 * (s + 1) := by omega
  have hBernoulli : padicValRat 2 (bernoulli (k + 1)) = -1 := by
    rw [hEvenIndex]
    exact Bernoulli.padicValRat_bernoulli (Nat.succ_pos s) (by simp)
  have hBernoulliNonzero : bernoulli (k + 1) ≠ 0 := by
    intro h
    rw [h, padicValRat.zero] at hBernoulli
    norm_num at hBernoulli
  have hEuler : (E k : ℚ) = (-1 : ℚ) ^ (s + 1) * (A 0 k : ℚ) := by
    rw [hs]
    exact_mod_cast signed_odd s
  have hBase : 0 < E 0 := by simp [E]
  have hEulerPos : 0 < E k := lt_of_lt_of_le hBase (monotone_E (Nat.zero_le k))
  have hSignedNonzero : (A 0 k : ℚ) ≠ 0 := by
    intro h
    have hEulerNonzero : (E k : ℚ) ≠ 0 := by positivity
    exact hEulerNonzero (by simpa [h] using hEuler)
  have hEulerVal : (padicValNat 2 (E k) : ℤ) = padicValRat 2 (A 0 k : ℚ) := by
    have h := congrArg (padicValRat 2) hEuler
    rw [padicValRat.mul (pow_ne_zero _ (by norm_num : (-1 : ℚ) ≠ 0)) hSignedNonzero] at h
    simpa only [padicValRat.of_nat, padicValRat.pow, padicValRat.neg,
      padicValRat.one, mul_zero, zero_add] using h
  let oddFactor : ℕ := 2 ^ (k + 1) - 1
  have hPowerPos : 0 < (2 : ℕ) ^ (k + 1) := by positivity
  have hOddFactor : ¬ 2 ∣ oddFactor := by
    have hDiv : 2 ∣ (2 : ℕ) ^ (k + 1) := by
      rw [pow_succ]
      exact dvd_mul_left 2 _
    dsimp [oddFactor]
    omega
  have hSplit : (2 : ℚ) ^ (k + 1) - 4 ^ (k + 1) =
      -((2 : ℚ) ^ (k + 1) * (oddFactor : ℚ)) := by
    rw [show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]
    dsimp [oddFactor]
    rw [Nat.cast_sub (show 1 ≤ (2 : ℕ) ^ (k + 1) by omega), Nat.cast_pow, Nat.cast_one]
    ring
  have hIndex : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hPower : (2 : ℚ) ^ (k + 1) ≠ 0 := by positivity
  have hOddNonzero : (oddFactor : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (fun h => hOddFactor (h.symm ▸ dvd_zero 2))
  have hTwoVal : padicValRat 2 (2 : ℚ) = 1 :=
    show padicValRat 2 ((2 : ℕ) : ℚ) = 1 from
      padicValRat.self (p := 2) (by decide)
  have hVal := congrArg (padicValRat 2) (signed_tangent_bernoulli k)
  rw [hSplit, padicValRat.mul hIndex hSignedNonzero,
    padicValRat.mul (neg_ne_zero.mpr (mul_ne_zero hPower hOddNonzero)) hBernoulliNonzero,
    padicValRat.neg, padicValRat.mul hPower hOddNonzero, padicValRat.pow,
    hTwoVal, padicValRat.of_nat (n := k + 1),
    padicValRat.of_nat (n := oddFactor), padicValNat.eq_zero_of_not_dvd hOddFactor,
    hBernoulli, ← hEulerVal] at hVal
  omega

end D5.S1.Recurrence.Periodic.EulerTangentValuation
