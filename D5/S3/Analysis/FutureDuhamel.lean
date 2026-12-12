/- GID: D5/S3/Analysis/FutureDuhamel
   generality: G
   mirror-B: D5/B/S3/Analysis/FutureDuhamel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus]
   utility: none
   digest: The future Duhamel integral solves the forced oscillator with its exact velocity. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Differentiation of the future Duhamel integral for a forced oscillator. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace D5.S3.Analysis.FutureDuhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem futureIntegral_hasDerivAt {F : ℝ → E} (hF : Integrable F)
    {t : ℝ} (ht : ContinuousAt F t) :
    HasDerivAt (fun x => ∫ u in Ioi x, F u) (-F t) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (a := t) hF.intervalIntegrable
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter ht
  have h' := (hasDerivAt_const t (∫ u in Ioi t, F u)).sub h
  simp only [zero_sub] at h'
  convert h' using 1
  ext x
  exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi
    (a := t) (b := x) hF.integrableOn hF.integrableOn)

omit [CompleteSpace E] in
private theorem integrable_sin_weight (F : ℝ → E) (hF : Integrable F) (k : ℝ) :
    Integrable (fun u => Real.sin (k * u) • F u) := by
  refine hF.norm.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
      hF.aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

omit [CompleteSpace E] in
private theorem integrable_cos_weight (F : ℝ → E) (hF : Integrable F) (k : ℝ) :
    Integrable (fun u => Real.cos (k * u) • F u) := by
  refine hF.norm.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
      hF.aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

/-- The future sine integral for the oscillator displacement at nonzero frequency. -/
noncomputable def displacement (k : ℝ) (F : ℝ → E) (t : ℝ) : E :=
  ∫ u in Ioi t, (Real.sin (k * (u - t)) / k) • F u

/-- The negative future cosine integral for the oscillator velocity. -/
noncomputable def velocity (k : ℝ) (F : ℝ → E) (t : ℝ) : E :=
  -∫ u in Ioi t, Real.cos (k * (u - t)) • F u

/-- The future Duhamel displacement and velocity satisfy the forced oscillator at every
continuity point of an integrable forcing. -/
theorem oscillator (k : ℝ) (hk : k ≠ 0) (F : ℝ → E) (hF : Integrable F)
    {t : ℝ} (ht : ContinuousAt F t) :
    HasDerivAt (displacement k F) (velocity k F t) t ∧
    HasDerivAt (velocity k F) (F t - k ^ 2 • displacement k F t) t := by
  let A : ℝ → E := fun x => ∫ u in Ioi x, Real.sin (k * u) • F u
  let B : ℝ → E := fun x => ∫ u in Ioi x, Real.cos (k * u) • F u
  have hA : HasDerivAt A (-(Real.sin (k * t) • F t)) t :=
    futureIntegral_hasDerivAt (integrable_sin_weight F hF k) <|
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.smul ht)
  have hB : HasDerivAt B (-(Real.cos (k * t) • F t)) t :=
    futureIntegral_hasDerivAt (integrable_cos_weight F hF k) <|
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.smul ht)
  have hDisp : displacement k F = fun x =>
    (Real.cos (k * x) / k) • A x - (Real.sin (k * x) / k) • B x := by
    funext x
    unfold displacement A B
    rw [← integral_smul, ← integral_smul]
    have h₁ : IntegrableOn (fun u => (Real.cos (k * x) / k) • Real.sin (k * u) • F u) (Ioi x) :=
      ((integrable_sin_weight F hF k).integrableOn (s := Ioi x)).smul _
    have h₂ : IntegrableOn (fun u => (Real.sin (k * x) / k) • Real.cos (k * u) • F u) (Ioi x) :=
      ((integrable_cos_weight F hF k).integrableOn (s := Ioi x)).smul _
    rw [← integral_sub h₁ h₂]
    apply integral_congr_ae
    filter_upwards with u
    rw [mul_sub, Real.sin_sub, sub_div, sub_smul, ← mul_smul, ← mul_smul]
    module
  have hVel : velocity k F = fun x =>
    -((Real.cos (k * x)) • B x + (Real.sin (k * x)) • A x) := by
    funext x
    unfold velocity A B
    rw [← integral_smul, ← integral_smul]
    have h₁ : IntegrableOn (fun u => (Real.cos (k * x)) • Real.cos (k * u) • F u) (Ioi x) :=
      ((integrable_cos_weight F hF k).integrableOn (s := Ioi x)).smul _
    have h₂ : IntegrableOn (fun u => (Real.sin (k * x)) • Real.sin (k * u) • F u) (Ioi x) :=
      ((integrable_sin_weight F hF k).integrableOn (s := Ioi x)).smul _
    rw [← integral_add h₁ h₂]
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    rw [mul_sub, Real.cos_sub, add_smul, ← mul_smul, ← mul_smul]
    module
  have hkt : HasDerivAt (fun x : ℝ => k * x) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hs : HasDerivAt (fun x => Real.sin (k * x)) (Real.cos (k * t) * k) t := hkt.sin
  have hc : HasDerivAt (fun x => Real.cos (k * x)) (-Real.sin (k * t) * k) t := hkt.cos
  constructor
  · rw [hDisp, hVel]
    convert ((hc.div_const k).smul hA).sub ((hs.div_const k).smul hB) using 1
    simp only [mul_div_cancel_right₀ _ hk, smul_neg, ← mul_smul]
    module
  · rw [hDisp, hVel]
    convert ((hc.smul hB).add (hs.smul hA)).neg using 1
    simp only [smul_neg, smul_sub, ← mul_smul]
    have htrig : Real.cos (k * t) * Real.cos (k * t) =
        1 - Real.sin (k * t) * Real.sin (k * t) := by
      nlinarith only [Real.cos_sq_add_sin_sq (k * t)]
    rw [htrig]
    have hcancel (c : ℝ) : k ^ 2 * (c / k) = k * c := by
      field_simp
    rw [hcancel, hcancel]
    module

end D5.S3.Analysis.FutureDuhamel
