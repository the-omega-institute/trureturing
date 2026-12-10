/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceUniformRatioCurvature
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceUniformRatioCurvature
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.MeanValue]
   utility: none
   digest: Uniform relative error of attained share curvature across tolerance ratios. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceExtremeRatioCurvature

/-! The endpoint stationary equation has a smooth coefficient after clearing its
reciprocal factors. Its cubic secants compare the saturation defect and the
minimizing displacement uniformly over the scale ratio. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceUniformRatioCurvature

open WeightedToleranceCrossover (anchor endpointDeriv outer profile profileDeriv profile_deriv
  profile_deriv_deriv reciprocal reciprocalDeriv)

private noncomputable def stationaryNumerator (t p x : ℝ) : ℝ :=
  (2 - 3 * x) * profile t p x - x * (1 - x) * profileDeriv t p x + p * anchor t * x ^ 3

private noncomputable def stationaryNumeratorDeriv (t p x : ℝ) : ℝ :=
  -3 * profile t p x + (1 - x) * profileDeriv t p x +
    x * (1 - x) * (t ^ 2 / (8 * Real.sqrt (1 - t * x) ^ 3)) + 3 * p * anchor t * x ^ 2

private theorem stationaryNumerator_origin (t p : ℝ) :
    stationaryNumerator t p 0 = 2 := by
  norm_num [stationaryNumerator, profile]

private theorem stationaryNumerator_hasDerivAt {t p x : ℝ} (hrad : 0 < 1 - t * x) :
    HasDerivAt (stationaryNumerator t p) (stationaryNumeratorDeriv t p x) x := by
  have hid := hasDerivAt_id x
  have hlinear := (hid.const_mul 3).const_sub 2
  have hproduct := hid.mul (hid.const_sub 1)
  have hprofile : HasDerivAt (profile t p) (profileDeriv t p x) x := profile_deriv hrad
  have hprofileDeriv : HasDerivAt (profileDeriv t p)
      (-(t ^ 2) / (8 * Real.sqrt (1 - t * x) ^ 3)) x := profile_deriv_deriv hrad
  unfold stationaryNumerator stationaryNumeratorDeriv
  convert ((hlinear.mul hprofile).sub (hproduct.mul hprofileDeriv)).add
    ((hid.pow 3).const_mul (p * anchor t)) using 1
  ring

private theorem endpointDeriv_eq {γ q t p x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    endpointDeriv γ q t p x = (8 - 2 * t) / (1 - x) ^ 2 *
      (γ * outer t - q * stationaryNumerator t p x / x ^ 3) := by
  unfold endpointDeriv stationaryNumerator reciprocal reciprocalDeriv
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceUniformRatioCurvature
