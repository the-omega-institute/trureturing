/- GID: D5/S3/Analysis/CentralSecondDifference
   generality: G
   mirror-B: D5/B/S3/Analysis/CentralSecondDifference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Analytic/Interpolation/ConcaveKernelDividedDifference]
   utility: none
   digest: An exact tent-weighted integral represents the central second difference. -/

import Mathlib.Analysis.Calculus.Deriv.ZPow
import D5.S3.Analytic.Interpolation.ConcaveKernelDividedDifference
import Mathlib.Tactic.Ring

/-! The centered inverse-power specialization of the divided-difference tent integral. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open D5.S3.Analytic.Interpolation.ConcaveKernelDividedDifference
open scoped Interval

namespace D5.S3.Analysis.CentralSecondDifference

private theorem eq_integral_tent (f f' f'' : ℝ → ℝ) (x h : ℝ) (hh : 0 ≤ h)
    (hf : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt f' (f'' t) t)
    (hf'' : ContinuousOn f'' (Icc (x - h) (x + h))) :
    f (x - h) - 2 * f x + f (x + h) =
      ∫ t in x - h..x + h, (h - |t - x|) * f'' t := by
  rcases hh.eq_or_lt with rfl | hh
  · simp
    ring
  have hleft : x - h < x := sub_lt_self _ hh
  have hright : x < x + h := lt_add_of_pos_right _ hh
  have he := intervalIntegral_tent_eq_slope_sub_slope hleft hright hf hf' hf''
  rw [show x - (x - h) = h by ring, show x + h - x = h by ring] at he
  have hscale : (∫ t in x - h..x + h, (h - |t - x|) * f'' t) =
      h * ∫ t in x - h..x + h,
        f'' t * min ((t - (x - h)) / h) ((x + h - t) / h) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rcases le_total t x with htx | hxt
    · rw [abs_of_nonpos (sub_nonpos.mpr htx), min_eq_left]
      · field_simp
        ring
      · exact (div_le_div_iff_of_pos_right hh).mpr (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr hxt), min_eq_right]
      · field_simp
        ring
      · exact (div_le_div_iff_of_pos_right hh).mpr (by linarith)
  rw [hscale, he]
  field_simp
  ring

/-- The tent representation of the central second difference of a nonnegative inverse power. -/
theorem inverse_pow (n : ℕ) (x h : ℝ) (hh : 0 ≤ h) (hx : h < x) :
    (x - h) ^ (-(n : ℤ)) - 2 * x ^ (-(n : ℤ)) + (x + h) ^ (-(n : ℤ)) =
      (n : ℝ) * (n + 1) * ∫ t in x - h..x + h,
        (h - |t - x|) * t ^ (-(n : ℤ) - 2) := by
  have hpos (t : ℝ) (ht : t ∈ Icc (x - h) (x + h)) : 0 < t :=
    (sub_pos.mpr hx).trans_le ht.1
  let p : ℤ := -(n : ℤ)
  have hf (t : ℝ) (ht : t ∈ Icc (x - h) (x + h)) :
      HasDerivAt (fun y : ℝ => y ^ p) ((p : ℝ) * t ^ (p - 1)) t :=
    hasDerivAt_zpow p t (Or.inl (hpos t ht).ne')
  have hf' (t : ℝ) (ht : t ∈ Icc (x - h) (x + h)) :
      HasDerivAt (fun y : ℝ => (p : ℝ) * y ^ (p - 1))
        ((p : ℝ) * (p - 1 : ℤ) * t ^ (p - 2)) t := by
    have hp : p - 1 - 1 = p - 2 := by ring
    simpa only [hp, mul_assoc] using
      (hasDerivAt_zpow (p - 1) t (Or.inl (hpos t ht).ne')).const_mul (p : ℝ)
  have hcont : ContinuousOn (fun t : ℝ => (p : ℝ) * (p - 1 : ℤ) * t ^ (p - 2))
      (Icc (x - h) (x + h)) :=
    fun t ht =>
      (NormedField.continuousAt_zpow.mpr (Or.inl (hpos t ht).ne')).continuousWithinAt.const_mul _
  have hcoef : (p : ℝ) * (p - 1 : ℤ) = (n : ℝ) * (n + 1) := by
    simp only [p, Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    ring
  rw [eq_integral_tent _ _ _ x h hh hf hf' hcont]
  simp_rw [hcoef, mul_left_comm (h - |_|)]
  rw [intervalIntegral.integral_const_mul]

end D5.S3.Analysis.CentralSecondDifference
