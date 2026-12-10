/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Deriv]
   utility: none
   digest: A quantitative outer-depth estimate for the weighted sampling cost. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
import Mathlib.Analysis.Convex.Deriv

/-! The positive inner-weight summand supplies a uniform convexity bound in the outer
coordinate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual

private theorem neg_log_sub_square_convex :
    ConvexOn ℝ (Ioc (0 : ℝ) 1) (fun x => -Real.log x - x ^ 2 / 2) := by
  have hderiv (x : ℝ) (hx : x ≠ 0) :
      HasDerivAt (fun y => -Real.log y - y ^ 2 / 2) (-x⁻¹ - x) x := by
    have hsq := ((hasDerivAt_id x).pow 2).div_const 2
    convert (Real.hasDerivAt_log hx).neg.sub hsq using 1
    · rfl
    · simp only [id_eq]
      ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc ..)
    (f' := fun x => -x⁻¹ - x) (f'' := fun x => 1 / x ^ 2 - 1) ?_ ?_ ?_ ?_
  · exact fun x hx => (hderiv x hx.1.ne').continuousAt.continuousWithinAt
  · intro x hx
    exact (hderiv x (interior_subset hx).1.ne').hasDerivWithinAt
  · intro x hx
    have hx₀ : 0 < x := (interior_subset hx).1
    have h := (((hasDerivAt_id x).inv hx₀.ne').neg.sub (hasDerivAt_id x))
    convert h.hasDerivWithinAt using 1
    · rfl
    · simp only [id_eq, one_div, neg_div, neg_neg]
  · intro x hx
    have hx' : x ∈ Ioc (0 : ℝ) 1 := interior_subset hx
    have hsq : x ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hx'.1.le (sub_nonneg.mpr hx'.2),
      hx'.2]
    exact sub_nonneg.mpr ((le_div_iff₀ (sq_pos_of_pos hx'.1)).2 (by simpa using hsq))

private def innerWeightTerm (β : ℝ) (z : ℝ × ℝ) : ℝ :=
  β * (((1 - z.2) ^ 2 + 3) /
    (z.1 ^ 2 * (2 - z.1) * (z.2 - z.1) * (2 - z.1 - z.2)))

private theorem inner_weight_term_floor {β : ℝ} (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ depthTriangle 1) :
    81 * β / 16 ≤ innerWeightTerm β z := by
  have ha : 0 < z.1 := hz.1
  have hab : z.1 < z.2 := hz.2.1
  have hb : z.2 ≤ 1 := hz.2.2
  have hb₀ : 0 < z.2 := ha.trans hab
  have hgap : 0 < z.2 - z.1 := sub_pos.mpr hab
  have hright : 0 < 2 - z.1 - z.2 := by linarith
  have hparts : (2 - z.1) * (2 - z.1 - z.2) ≤ 4 := by
    calc
      _ ≤ 2 * 2 := mul_le_mul (by linarith) (by linarith) hright.le (by norm_num)
      _ = 4 := by norm_num
  have hcubic : 27 * (z.1 ^ 2 * (z.2 - z.1)) ≤ 4 := by
    have hcube : z.2 ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ hb₀.le hb 3
    have hs := mul_nonneg (sq_nonneg (3 * z.1 - 2 * z.2))
      (show 0 ≤ 3 * z.1 + z.2 by positivity)
    nlinarith only [hcube, hs]
  have hden : 0 < z.1 ^ 2 * (2 - z.1) * (z.2 - z.1) * (2 - z.1 - z.2) :=
    mul_pos (mul_pos (mul_pos (sq_pos_of_pos ha) (by linarith)) hgap) hright
  have hmax : 81 * (z.1 ^ 2 * (2 - z.1) * (z.2 - z.1) * (2 - z.1 - z.2)) ≤ 48 := by
    have hm := mul_le_mul (show z.1 ^ 2 * (z.2 - z.1) ≤ 4 / 27 by linarith)
      hparts (mul_nonneg (by linarith : 0 ≤ 2 - z.1) hright.le)
      (by norm_num)
    linarith only [show z.1 ^ 2 * (2 - z.1) * (z.2 - z.1) * (2 - z.1 - z.2) =
      (z.1 ^ 2 * (z.2 - z.1)) * ((2 - z.1) * (2 - z.1 - z.2)) by ring, hm]
  unfold innerWeightTerm
  rw [← mul_div_assoc, le_div_iff₀ hden]
  nlinarith only [mul_le_mul_of_nonneg_left hmax hβ.le,
    mul_nonneg hβ.le (sq_nonneg (1 - z.2))]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual
