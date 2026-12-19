/- GID: D5/S3/Analytic/Fourier/CauchyCornerFinitePartResidual
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerFinitePartResidual
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A positive residual bound for the symmetric Cauchy corner finite part. -/

import D5.S3.Analytic.Fourier.CauchyCornerFinitePart
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # A lower bound for the residual of the symmetric Cauchy corner finite part -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open D5.S3.Analytic.Fourier.CauchyCornerFinitePart

namespace D5.S3.Analytic.Fourier.CauchyCornerFinitePartResidual

private def primitive (r : ℝ) : ℝ :=
  (Real.arsinh (2 * r) - Real.log (1 + 2 * r)) / 2

/-- The closed-form lower bound for the remaining finite part at radius `r ≥ 0`. -/
def residualLowerBound (r : ℝ) : ℝ := Real.log 2 / 2 - primitive r

private theorem density_integral {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    (∫ x in r..R, incrementDensity x) = primitive R - primitive r := by
  have hlinear (x : ℝ) : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hpos (x : ℝ) (hx : x ∈ Icc r R) : 0 < 1 + 2 * x := by
    linarith [hr.trans hx.1]
  have hsqrt : Continuous (fun x : ℝ => (Real.sqrt (1 + 4 * x ^ 2))⁻¹) :=
    (by fun_prop : Continuous fun x : ℝ => Real.sqrt (1 + 4 * x ^ 2)).inv₀
      (fun x => by positivity)
  have hcomp : ContinuousOn (fun x : ℝ => (1 + 2 * x)⁻¹) (Icc r R) :=
    (by fun_prop : Continuous fun x : ℝ => 1 + 2 * x).continuousOn.inv₀
      (fun x hx => (hpos x hx).ne')
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le h]
    intro x hx
    have ha := (Real.hasDerivAt_arsinh (2 * x)).comp x (hlinear x)
    have hl := (Real.hasDerivAt_log (hpos x hx).ne').comp x ((hlinear x).const_add 1)
    have hderiv := (ha.sub hl).div_const 2
    change HasDerivAt primitive
      (((Real.sqrt (1 + (2 * x) ^ 2))⁻¹ * 2 - (1 + 2 * x)⁻¹ * 2) / 2) x at hderiv
    convert hderiv using 1
    change (Real.sqrt (1 + 4 * x ^ 2))⁻¹ - (1 + 2 * x)⁻¹ = _
    rw [show (2 * x) ^ 2 = 4 * x ^ 2 by ring]
    ring
  · exact (hsqrt.continuousOn.sub hcomp).intervalIntegrable_of_Icc h

private theorem residual_pos {r : ℝ} (hr : 0 ≤ r) : 0 < residualLowerBound r := by
  have hs : Real.sqrt (1 + (2 * r) ^ 2) < 2 + 2 * r := by
    apply (Real.sqrt_lt' (by positivity)).2
    nlinarith
  have ha : 0 < 2 * r + Real.sqrt (1 + (2 * r) ^ 2) := by positivity
  have hb : 0 < 1 + 2 * r := by positivity
  have hratio : (2 * r + Real.sqrt (1 + (2 * r) ^ 2)) / (1 + 2 * r) < 2 :=
    (div_lt_iff₀ hb).2 (by linarith)
  have hlog := Real.log_lt_log (div_pos ha hb) hratio
  rw [Real.log_div ha.ne' hb.ne'] at hlog
  unfold residualLowerBound primitive Real.arsinh
  linarith only [hlog]

private def scaledResidual (t : ℝ) : ℝ :=
  Real.log (2 * (1 + t) / (1 + Real.sqrt (1 + t ^ 2))) / 2

private theorem residual_eq_scaled {r : ℝ} (hr : 0 < r) :
    residualLowerBound r = scaledResidual (2 * r)⁻¹ := by
  have h : 0 < 2 * r := by positivity
  have hs : Real.sqrt (1 + (2 * r) ^ 2) =
      (2 * r) * Real.sqrt (1 + ((2 * r)⁻¹) ^ 2) := by
    calc
      _ = Real.sqrt ((2 * r) ^ 2 * (1 + ((2 * r)⁻¹) ^ 2)) := by
        congr 1
        field_simp [h.ne']
        ring
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]
  have ha : 0 < 2 * r + Real.sqrt (1 + (2 * r) ^ 2) := by positivity
  have hb : 0 < 1 + 2 * r := by positivity
  have hratio : 2 / ((2 * r + Real.sqrt (1 + (2 * r) ^ 2)) / (1 + 2 * r)) =
      2 * (1 + (2 * r)⁻¹) / (1 + Real.sqrt (1 + ((2 * r)⁻¹) ^ 2)) := by
    have hc : 0 < 1 + Real.sqrt (1 + ((2 * r)⁻¹) ^ 2) := by positivity
    rw [hs]
    field_simp [h.ne', hc.ne']
    ring
  unfold residualLowerBound primitive Real.arsinh scaledResidual
  rw [← Real.log_div ha.ne' hb.ne', ← sub_div,
    ← Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (div_pos ha hb).ne', hratio]

private theorem scaledResidual_zero : scaledResidual 0 = 0 := by
  norm_num [scaledResidual]

private theorem scaledResidual_deriv : HasDerivAt scaledResidual (1 / 2) 0 := by
  have hnum : HasDerivAt (fun t : ℝ => 2 * (1 + t)) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul 2
  have hsq : HasDerivAt (fun t : ℝ => 1 + t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1
  have hden : HasDerivAt (fun t : ℝ => 1 + Real.sqrt (1 + t ^ 2)) 0 0 := by
    simpa using (hsq.sqrt (by norm_num)).const_add 1
  have hquot : HasDerivAt (fun t : ℝ => 2 * (1 + t) / (1 + Real.sqrt (1 + t ^ 2))) 1 0 := by
    convert hnum.div hden (by norm_num) using 1 <;> norm_num
  have harg : 2 * (1 + (0 : ℝ)) / (1 + Real.sqrt (1 + (0 : ℝ) ^ 2)) = 1 := by norm_num
  have hne : 2 * (1 + (0 : ℝ)) / (1 + Real.sqrt (1 + (0 : ℝ) ^ 2)) ≠ 0 := by
    rw [harg]
    exact one_ne_zero
  have hlog := (Real.hasDerivAt_log hne).comp 0 hquot
  change HasDerivAt (Real.log ∘ _) ((2 * (1 + (0 : ℝ)) /
    (1 + Real.sqrt (1 + (0 : ℝ) ^ 2)))⁻¹ * 1) 0 at hlog
  rw [harg, inv_one, one_mul] at hlog
  exact hlog.div_const 2

private theorem inverse_scale_limit : Tendsto (fun r : ℝ => (2 * r)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by norm_num))

private theorem primitive_limit : Tendsto primitive atTop (𝓝 (Real.log 2 / 2)) := by
  have hscale : Tendsto scaledResidual (𝓝 0) (𝓝 (scaledResidual 0)) :=
    scaledResidual_deriv.continuousAt
  rw [scaledResidual_zero] at hscale
  have hconst : Tendsto (fun _ : ℝ => Real.log 2 / 2) atTop (𝓝 (Real.log 2 / 2)) :=
    tendsto_const_nhds
  have hlim := hconst.sub (hscale.comp inverse_scale_limit)
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change Real.log 2 / 2 - scaledResidual (2 * r)⁻¹ = primitive r
  rw [← residual_eq_scaled hr, residualLowerBound, sub_sub_cancel]

private theorem residual_rate :
    Tendsto (fun r : ℝ => r * residualLowerBound r) atTop (𝓝 (1 / 4)) := by
  have hinv : Tendsto (fun r : ℝ => (2 * r)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨inverse_scale_limit, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (show 0 < (2 * r)⁻¹ by positivity).ne'
  have hslope := scaledResidual_deriv.tendsto_slope_zero.comp hinv
  have hlim := hslope.const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change (1 / 2 : ℝ) * ((2 * r)⁻¹)⁻¹ •
    (scaledResidual (0 + (2 * r)⁻¹) - scaledResidual 0) = _
  rw [zero_add, scaledResidual_zero, sub_zero, inv_inv, smul_eq_mul, residual_eq_scaled hr]
  ring

/-- The limiting finite part has an explicit strictly positive residual lower bound at every
nonnegative radius. The lower bound multiplied by the radius tends to one quarter. -/
theorem cauchy_corner_finite_part_residual :
    ∃ d ∈ Icc (Real.log 2 / 2) (Real.sqrt 2), Tendsto finitePart atTop (𝓝 d) ∧
      (∀ r : ℝ, 0 ≤ r → 0 < residualLowerBound r ∧ residualLowerBound r ≤ d - finitePart r) ∧
      Tendsto (fun r : ℝ => r * residualLowerBound r) atTop (𝓝 (1 / 4)) := by
  obtain ⟨hzero, hincrement, d, hd, hlim⟩ := cauchy_corner_finite_part
  have hbound (r : ℝ) (hr : 0 ≤ r) : residualLowerBound r ≤ d - finitePart r := by
    refine le_of_tendsto_of_tendsto (primitive_limit.sub_const (primitive r))
      (hlim.sub_const (finitePart r)) ?_
    filter_upwards [eventually_ge_atTop r] with R hR
    simpa only [density_integral hr hR] using (hincrement r R hr hR).1
  have hlow := hbound 0 le_rfl
  simp only [residualLowerBound, primitive, mul_zero, add_zero, Real.arsinh_zero,
    Real.log_one, sub_zero, zero_div, hzero] at hlow
  exact ⟨d, ⟨hlow, hd.2⟩, hlim, fun r hr => ⟨residual_pos hr, hbound r hr⟩, residual_rate⟩

end D5.S3.Analytic.Fourier.CauchyCornerFinitePartResidual
