/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/CertifiedBand
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/CertifiedBand
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit two-scale prime leading-digit band for every real cutoff at least ten to the nineteenth. -/

import D5.S3.Analytic.Asymptotics.PrimeDigits.ConditionalBand
import D5.S3.Zeros.GRH
import D5.S3.Weil.Mertens.Cryptids.Schoenfeld
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Hyman

/-- Hyman, arXiv:2612.00674v1, §6.1 Open Problem 1, with the explicit constant 3 and a stronger logarithmic-scale bound. -/
theorem strict_band {N : ℝ} (hN : (10 : ℝ)^19 ≤ N) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    |primeLeading d N / (Nat.primeCounting ⌊N⌋₊ : ℝ) -
      P d (η N) - Φ d (η N) / (K N : ℝ)| <
        15 / ((K N : ℝ) * Real.log 10)^2 ∧
    |primeLeading d N / (Nat.primeCounting ⌊N⌋₊ : ℝ) -
      P d (η N) - Φ d (η N) / (K N : ℝ)| < 3 / (K N : ℝ)^2 := by
  have supplier : PsiEstimate := by
    intro x hx
    exact ConjectureMachines.Semantics.Riemann.abs_psi_sub_self_le_seven_eighths_of_five_thousand_le
      riemannHypothesis hx
  have hband := strict_band_of_psiEstimate supplier hN hd hd'
  refine ⟨hband, hband.trans ?_⟩
  have hK : (K N : ℝ) ≠ 0 := by
    have upper := (pow_K_bounds ((by norm_num : (1 : ℝ) ≤ 10^19).trans hN)).2
    have nonzero : K N ≠ 0 := by
      intro hzero
      rw [hzero] at upper
      norm_num at upper
      exact (not_lt_of_ge ((by norm_num : (10 : ℝ) ≤ 10^19).trans hN)) upper
    exact_mod_cast nonzero
  have hlog : 23 / 10 < Real.log 10 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hconstant : 15 < 3 * (Real.log 10)^2 := by
    nlinarith [sq_nonneg (Real.log 10 - 23 / 10)]
  rw [mul_pow, div_lt_div_iff₀
    (mul_pos (sq_pos_of_ne_zero hK) (sq_pos_of_pos (by linarith : 0 < Real.log 10)))
    (sq_pos_of_ne_zero hK)]
  nlinarith only [mul_lt_mul_of_pos_left hconstant (sq_pos_of_ne_zero hK)]

end Hyman
