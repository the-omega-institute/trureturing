/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/RHMangoldtRampTent
   generality: G
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/RHMangoldtRampTent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact tent response of a normalized positive-part ramp. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent

/-- The response retains the positive part of the smaller of two affine expressions. -/
def rampTent (p q y x : ℝ) : ℝ := max (min (p * x - q * y) (p * y - q * x)) 0

/-- The weighted midpoint excess of a positive-part ramp equals its exact tent response. -/
theorem ramp_midpoint_excess_eq_max_min {p q x y : ℝ}
    (hq : 0 ≤ q) (hqp : q ≤ p) (hy : 0 ≤ y) :
    max (p * x - q * y) 0 + max (q * x - p * y) 0 - (p + q) * max (x - y) 0 =
      rampTent p q y x := by
  unfold rampTent
  have hp : 0 ≤ p := hq.trans hqp
  rcases le_total y x with hyx | hxy
  · have hd : 0 ≤ x - y := sub_nonneg.mpr hyx
    have hfirst : 0 ≤ p * x - q * y :=
      sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hqp hy).trans
        (mul_le_mul_of_nonneg_left hyx hp))
    have hmin : p * y - q * x ≤ p * x - q * y := by
      nlinarith only [mul_nonneg (add_nonneg hp hq) hd]
    rw [max_eq_left hfirst, max_eq_left hd, min_eq_right hmin]
    rcases le_total 0 (q * x - p * y) with hs | hs
    · have ht : p * y - q * x ≤ 0 := by nlinarith only [hs]
      rw [max_eq_left hs, max_eq_right ht]
      ring
    · have ht : 0 ≤ p * y - q * x := by nlinarith only [hs]
      rw [max_eq_right hs, max_eq_left ht]
      ring
  · have hd : x - y ≤ 0 := sub_nonpos.mpr hxy
    have hsecond : q * x - p * y ≤ 0 :=
      sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hxy hq).trans
        (mul_le_mul_of_nonneg_right hqp hy))
    have hmin : p * x - q * y ≤ p * y - q * x := by
      nlinarith only [mul_nonneg (add_nonneg hp hq) (sub_nonneg.mpr hxy)]
    simp only [max_eq_right hsecond, max_eq_right hd, min_eq_left hmin,
      add_zero, mul_zero, sub_zero]

end D5.S3.Weil.Mertens.IntegratedExplicit.RHMangoldtRampTent
