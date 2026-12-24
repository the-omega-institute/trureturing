/- GID: D5/S3/Analytic/Fourier/GaussianParityTrialGap
   generality: I
   mirror-B: D5/B/S3/Analytic/Fourier/GaussianParityTrialGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The unit-window parity trial gap has an all-offset cubic remainder. -/

import D5.S3.Fourier.Concentration.FiniteSincCollisionMoment
import D5.S3.Weil.BurnolGram.DyadicOffAxisFloor
import D5.S3.Weil.ZetaBridge.PhysicalCompressedCosineMatrix

/-!
The signed difference of the even and odd trial values at a sinc zero.
See the [finite trial-value estimate for Appendix H](https://github.com/the-omega-institute/trureturing-books/issues/9221#issuecomment-7537751831).
-/

set_option autoImplicit false

namespace D5.S3.Analytic.Fourier.GaussianParityTrialGap

open D5.S3.Fourier.Concentration.FiniteSincCollisionMoment (intervalMean intervalMean_cos)
open D5.S3.Weil.BurnolGram.DyadicOffAxisFloor (real_sinc_lower)
open Real

private theorem trial_gap_eq_sinc (b u : ℝ) :
    2 * (intervalMean 1 (fun x => cos (b * x) * cos ((b + u) * x)) ^ 2 -
      intervalMean 1 (fun x => sin (b * x) * sin ((b + u) * x)) ^ 2) =
      2 * sinc u * sinc (2 * b + u) := by
  let low (x : ℝ) := cos (u * x)
  let high (x : ℝ) := cos ((2 * b + u) * x)
  have hl : Continuous low := by unfold low; fun_prop
  have hh : Continuous high := by unfold high; fun_prop
  have mean_cos (v : ℝ) : intervalMean 1 (fun x => cos (v * x)) = sinc v := by
    simpa using intervalMean_cos (a := 1) zero_lt_one v 0
  have ho : (fun x => sin (b * x) * sin ((b + u) * x)) =
      fun x => (1 / 2) * (low x - high x) := by
    funext x
    have h := two_mul_sin_mul_sin (b * x) ((b + u) * x)
    rw [show b * x - (b + u) * x = -(u * x) by ring, cos_neg,
      show b * x + (b + u) * x = (2 * b + u) * x by ring] at h
    dsimp [low, high]
    linarith
  have hlow : intervalMean 1 low = sinc u := mean_cos u
  have hhigh : intervalMean 1 high = sinc (2 * b + u) := mean_cos (2 * b + u)
  have heven : intervalMean 1 (fun x => cos (b * x) * cos ((b + u) * x)) =
      (sinc u + sinc (2 * b + u)) / 2 := by
    have h := PhysicalCompressedCosineMatrix.integral_cos_product_centered 1 b (b + u) 0
    simp only [zero_div, sub_zero, add_zero, mul_zero, cos_zero, one_mul, mul_one,
      PhysicalCompressedCosineMatrix.S] at h
    rw [show b - (b + u) = -u by ring, sinc_neg,
      show b + (b + u) = 2 * b + u by ring] at h
    rw [intervalMean, smul_eq_mul, h]
    ring
  have hodd : intervalMean 1 (fun x => sin (b * x) * sin ((b + u) * x)) =
      (intervalMean 1 low - intervalMean 1 high) / 2 := by
    rw [ho]
    simp only [intervalMean, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hl.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
      smul_eq_mul]
    ring
  rw [heven, hodd, hlow, hhigh]
  ring

private theorem abs_sinc_sq_sub_one_le (u : ℝ) : |sinc u ^ 2 - 1| ≤ |u| ^ 2 / 3 := by
  have hdiff : |sinc u - 1| ≤ |u| ^ 2 / 6 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sinc_le_one u)), sq_abs]
    linarith [real_sinc_lower u]
  calc
    |sinc u ^ 2 - 1| ≤ |sinc u - 1| * 2 := by
      have h := abs_pow_sub_pow_le (sinc u) (1 : ℝ) 2
      rw [abs_one, max_eq_right (abs_sinc_le_one u)] at h
      norm_num at h
      exact h
    _ ≤ (|u| ^ 2 / 6) * 2 := mul_le_mul_of_nonneg_right hdiff (by norm_num)
    _ = _ := by ring

private theorem near_sinc_trial_gap (b u : ℝ) (hb : 0 < b) (hz : sin (2 * b) = 0)
    (hu : |u| ≤ b) :
    |2 * sinc u * sinc (2 * b + u) - cos (2 * b) * (u / b - u ^ 2 / (2 * b ^ 2))| ≤
      (2 / (3 * b) + 1 / (2 * b ^ 3)) * |u| ^ 3 := by
  have hd : b ≤ 2 * b + u := by linarith [neg_abs_le u]
  have hdpos : 0 < 2 * b + u := hb.trans_le hd
  have hsin : sin u = u * sinc u := by
    rw [Real.sinc_eq_dslope]
    simpa only [sub_zero, smul_eq_mul] using
      (sub_smul_dslope_of_zero (f := sin) (a := (0 : ℝ)) Real.sin_zero u).symm
  have hs : sinc (2 * b + u) = cos (2 * b) * (u * sinc u) / (2 * b + u) := by
    rw [sinc_of_ne_zero hdpos.ne', sin_add, hz, zero_mul, zero_add, ← hsin]
  have heq :
      2 * sinc u * sinc (2 * b + u) - cos (2 * b) * (u / b - u ^ 2 / (2 * b ^ 2)) =
      cos (2 * b) * (2 * u * (sinc u ^ 2 - 1) / (2 * b + u) +
        u ^ 3 / (2 * b ^ 2 * (2 * b + u))) := by
    rw [hs]
    field_simp [hb.ne', hdpos.ne']
    ring
  have hfirst : |2 * u * (sinc u ^ 2 - 1) / (2 * b + u)| ≤
      2 / (3 * b) * |u| ^ 3 := by
    rw [abs_div, abs_of_pos hdpos, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * |u| * (|u| ^ 2 / 3)) / (2 * b + u) := by
        gcongr
        exact abs_sinc_sq_sub_one_le u
      _ ≤ (2 * |u| * (|u| ^ 2 / 3)) / b :=
        div_le_div_of_nonneg_left (by positivity) hb hd
      _ = _ := by ring
  have hsecond : |u ^ 3 / (2 * b ^ 2 * (2 * b + u))| ≤ 1 / (2 * b ^ 3) * |u| ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < 2 * b ^ 2 * (2 * b + u))]
    calc
      _ ≤ |u| ^ 3 / (2 * b ^ 2 * b) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hd (by positivity))
      _ = _ := by ring
  rw [heq, abs_mul]
  calc
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)
    _ ≤ _ := by
      rw [one_mul, add_mul]
      exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)

private theorem far_sinc_trial_gap (b u : ℝ) (hb : 0 < b) (hu : b < |u|) :
    |2 * sinc u * sinc (2 * b + u) - cos (2 * b) * (u / b - u ^ 2 / (2 * b ^ 2))| ≤
      (7 / (2 * b ^ 3)) * |u| ^ 3 := by
  have hsinc : |2 * sinc u * sinc (2 * b + u)| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * 1) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_sinc_le_one _) (by norm_num))
          (abs_sinc_le_one _) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hpoly : |cos (2 * b) * (u / b - u ^ 2 / (2 * b ^ 2))| ≤
      |u| / b + |u| ^ 2 / (2 * b ^ 2) := by
    rw [abs_mul]
    calc
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        refine (abs_sub _ _).trans ?_
        rw [abs_div, abs_div, abs_pow, abs_of_pos hb,
          abs_of_pos (by positivity : 0 < 2 * b ^ 2)]
  let r := |u| / b
  have hr : 1 ≤ r := (le_div_iff₀ hb).mpr (by simpa using hu.le)
  have hr2 : r ≤ r ^ 2 := le_self_pow₀ hr (by decide)
  have hr3 : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ hr (by decide)
  calc
    _ ≤ 2 + (|u| / b + |u| ^ 2 / (2 * b ^ 2)) :=
      (abs_sub _ _).trans (add_le_add hsinc hpoly)
    _ = 2 + r + r ^ 2 / 2 := by dsimp [r]; ring
    _ ≤ 7 / 2 * r ^ 3 := by linarith
    _ = _ := by dsimp [r]; ring

/-- At a positive zero of the doubled-frequency sine, the signed difference of the unit-window
trial values has the stated cubic error for every real frequency offset. -/
theorem abs_trial_gap_sub_quadratic_le (b u : ℝ) (hb : 0 < b) (hz : sin (2 * b) = 0) :
    |2 * (intervalMean 1 (fun x => cos (b * x) * cos ((b + u) * x)) ^ 2 -
      intervalMean 1 (fun x => sin (b * x) * sin ((b + u) * x)) ^ 2) -
      cos (2 * b) * (u / b - u ^ 2 / (2 * b ^ 2))| ≤
      (2 / (3 * b) + 7 / (2 * b ^ 3)) * |u| ^ 3 := by
  rw [trial_gap_eq_sinc]
  by_cases hu : |u| ≤ b
  · refine (near_sinc_trial_gap b u hb hz hu).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · refine (far_sinc_trial_gap b u hb (lt_of_not_ge hu)).trans ?_
    rw [add_mul]
    exact le_add_of_nonneg_left (by positivity)

end D5.S3.Analytic.Fourier.GaussianParityTrialGap
