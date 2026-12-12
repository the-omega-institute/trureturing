/- GID: D5/S3/Analysis/CentralSecondDifference
   generality: G
   mirror-B: D5/B/S3/Analysis/CentralSecondDifference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.ZPow, mathlib/module/Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts]
   utility: none
   digest: An exact tent-weighted integral represents the central second difference. -/

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring

/-! Exact central second differences and their inverse-power specialization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped Interval

namespace D5.S3.Analysis.CentralSecondDifference

/-- The central second difference is the second derivative integrated against the tent weight. -/
theorem eq_integral_tent (f f' f'' : ℝ → ℝ) (x h : ℝ) (hh : 0 ≤ h)
    (hf : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt f' (f'' t) t)
    (hf'' : ContinuousOn f'' (Icc (x - h) (x + h))) :
    f (x - h) - 2 * f x + f (x + h) =
      ∫ t in x - h..x + h, (h - |t - x|) * f'' t := by
  have hleft : x - h ≤ x := sub_le_self _ hh
  have hright : x ≤ x + h := le_add_of_nonneg_right hh
  have hsubL : [[x - h, x]] ⊆ Icc (x - h) (x + h) := by
    rw [uIcc_of_le hleft]
    exact Icc_subset_Icc le_rfl hright
  have hsubR : [[x, x + h]] ⊆ Icc (x - h) (x + h) := by
    rw [uIcc_of_le hright]
    exact Icc_subset_Icc hleft le_rfl
  have hbL := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ => t - (x - h)) (u' := fun _ => 1) (v := f') (v' := f'')
    (fun t (_ : t ∈ [[x - h, x]]) => (hasDerivAt_id t).sub_const _)
    (fun t ht => hf' t (hsubL ht)) intervalIntegrable_const
    ((hf''.mono hsubL).intervalIntegrable)
  have hbR := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ => (x + h) - t) (u' := fun _ => -1) (v := f') (v' := f'')
    (fun t (_ : t ∈ [[x, x + h]]) => (hasDerivAt_id t).const_sub _)
    (fun t ht => hf' t (hsubR ht)) intervalIntegrable_const
    ((hf''.mono hsubR).intervalIntegrable)
  have hfL := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hf t (hsubL ht))
    ((HasDerivAt.continuousOn fun t ht => hf' t (hsubL ht)).intervalIntegrable)
  have hfR := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hf t (hsubR ht))
    ((HasDerivAt.continuousOn fun t ht => hf' t (hsubR ht)).intervalIntegrable)
  simp only [one_mul, sub_self, zero_mul, sub_zero] at hbL
  simp only [neg_one_mul, intervalIntegral.integral_neg, sub_self, zero_mul, zero_sub,
    sub_neg_eq_add] at hbR
  rw [hfL] at hbL
  rw [hfR] at hbR
  have htentL : (∫ t in x - h..x, (h - |t - x|) * f'' t) =
      ∫ t in x - h..x, (t - (x - h)) * f'' t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hleft] at ht
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    congr 1
    ring
  have htentR : (∫ t in x..x + h, (h - |t - x|) * f'' t) =
      ∫ t in x..x + h, (x + h - t) * f'' t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hright] at ht
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    congr 1
    ring
  have htent : ContinuousOn (fun t => (h - |t - x|) * f'' t)
      (Icc (x - h) (x + h)) := by
    have hw : Continuous (fun t : ℝ => h - |t - x|) :=
      continuous_const.sub (continuous_id.sub continuous_const).abs
    exact hw.continuousOn.mul hf''
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((htent.mono hsubL).intervalIntegrable) ((htent.mono hsubR).intervalIntegrable),
    htentL, htentR, hbL, hbR]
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
    fun t ht => (NormedField.continuousAt_zpow.mpr (Or.inl (hpos t ht).ne')).continuousWithinAt.const_mul _
  have hcoef : (p : ℝ) * (p - 1 : ℤ) = (n : ℝ) * (n + 1) := by
    simp only [p, Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    ring
  rw [eq_integral_tent _ _ _ x h hh hf hf' hcont]
  simp_rw [hcoef, mul_left_comm (h - |_|)]
  rw [intervalIntegral.integral_const_mul]

end D5.S3.Analysis.CentralSecondDifference
