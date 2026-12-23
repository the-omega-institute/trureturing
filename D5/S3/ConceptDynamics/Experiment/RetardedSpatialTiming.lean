/- GID: D5/S3/ConceptDynamics/Experiment/RetardedSpatialTiming
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Experiment/RetardedSpatialTiming
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp spatial phase sensitivity and the integrated quadratic residual. -/

import D5.S3.ConceptDynamics.Experiment.RetardedTidalTaylor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Bounds.Defs

/-! A spatial timing field shares one phase shift across the local filtered response. -/

set_option autoImplicit false

open MeasureTheory

namespace D5.S3.ConceptDynamics.Experiment.RetardedSpatialTiming

private theorem scalar_residual (f : ℝ → ℝ) (time step cap : ℝ)
    (hd : DifferentiableAt ℝ f time)
    (hs : ContDiffOn ℝ 2 f (Set.uIcc time (time + step)))
    (hc : ∀ s ∈ Set.uIcc time (time + step), |iteratedDeriv 2 f s| ≤ cap) :
    |f (time + step) - f time - step * deriv f time| ≤ step^2 / 2 * cap := by
  let μ : Measure Unit := Measure.dirac ()
  have result := RetardedTidalTaylor.common_shift_remainder
    (Y := Unit) (J := Unit) μ (fun _ => 1) (fun _ => 0) (fun _ => cap)
    (fun _ => 1) (fun _ => 0) 1 (fun _ => f) time step
    (Filter.Eventually.of_forall (fun _ => zero_le_one))
    (Filter.Eventually.of_forall (fun _ _ => by simpa using And.intro hd (And.intro hs hc)))
    (fun _ => by simp)
    (fun _ => by simp)
    (fun _ => by simp)
    (by simp)
  simpa [RetardedTidalTiming.readout, μ] using result

/-- The positive linear endpoint is attained by a measurable sign field. The nonlinear
difference from the linear response has a quadratic bound. In a retarded filter, each local
response includes all signed taps evaluated with the same shift at that source point. -/
theorem spatial_shift_envelope {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (localResponse : Y → ℝ → ℝ) (curvatureCap : Y → ℝ) (time radius : ℝ)
    (radius_nonneg : 0 ≤ radius)
    (curvature : ∀ᵐ y ∂μ, DifferentiableAt ℝ (localResponse y) time ∧
      ∀ step : ℝ, |step| ≤ radius →
        ContDiffOn ℝ 2 (localResponse y) (Set.uIcc time (time + step)) ∧
        ∀ s ∈ Set.uIcc time (time + step), |iteratedDeriv 2 (localResponse y) s| ≤ curvatureCap y)
    (slope_integrable : Integrable (fun y => deriv (localResponse y) time) μ)
    (cap_integrable : Integrable curvatureCap μ)
    (response_integrable : ∀ offset : Y → ℝ, Measurable offset →
      (∀ᵐ y ∂μ, |offset y| ≤ radius) →
      Integrable (fun y => localResponse y (time + offset y)) μ) :
    IsGreatest
      { value : ℝ | ∃ offset : Y → ℝ, Measurable offset ∧ (∀ᵐ y ∂μ, |offset y| ≤ radius) ∧
          (∫ y, offset y * deriv (localResponse y) time ∂μ) = value }
      (radius * ∫ y, |deriv (localResponse y) time| ∂μ) ∧
    ∀ offset : Y → ℝ, Measurable offset → (∀ᵐ y ∂μ, |offset y| ≤ radius) →
      |(∫ y, localResponse y (time + offset y) ∂μ) - (∫ y, localResponse y time ∂μ) -
          (∫ y, offset y * deriv (localResponse y) time ∂μ)| ≤
        radius^2 / 2 * ∫ y, curvatureCap y ∂μ := by
  let slope y := deriv (localResponse y) time
  let measured := slope_integrable.aestronglyMeasurable.mk slope
  have measurable_slope : Measurable measured := slope_integrable.aestronglyMeasurable.measurable_mk
  have slope_eq : slope =ᵐ[μ] measured := slope_integrable.aestronglyMeasurable.ae_eq_mk
  have product_integrable (offset : Y → ℝ) (hoffset : Measurable offset)
      (hbound : ∀ᵐ y ∂μ, |offset y| ≤ radius) :
      Integrable (fun y => offset y * slope y) μ := by
    apply Integrable.mono' (slope_integrable.abs.const_mul radius)
      (hoffset.aestronglyMeasurable.mul slope_integrable.aestronglyMeasurable)
    filter_upwards [hbound] with y hy
    change ‖offset y * slope y‖ ≤ radius * |slope y|
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  constructor
  · constructor
    · let extremal y := if 0 ≤ measured y then radius else -radius
      refine ⟨extremal, measurable_const.ite ?_ measurable_const, ?_, ?_⟩
      · exact measurableSet_le measurable_const measurable_slope
      · filter_upwards [] with y
        by_cases hy : 0 ≤ measured y <;> simp [extremal, hy, abs_of_nonneg radius_nonneg]
      · rw [← integral_const_mul radius]
        apply integral_congr_ae
        filter_upwards [slope_eq] with y hy
        change extremal y * slope y = radius * |slope y|
        rw [hy]
        rcases le_total 0 (measured y) with hp | hn
        · simp [extremal, hp, abs_of_nonneg hp]
        · by_cases hz : 0 ≤ measured y
          · simp [extremal, hz, abs_of_nonneg hz]
          · simp [extremal, hz, abs_of_nonpos hn]
    · rintro value ⟨offset, hoffset, hbound, rfl⟩
      rw [← integral_const_mul radius]
      apply integral_mono_ae (product_integrable offset hoffset hbound)
        (slope_integrable.abs.const_mul radius)
      filter_upwards [hbound] with y hy
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  · intro offset hoffset hbound
    have reference : Integrable (fun y => localResponse y time) μ := by
      simpa using response_integrable (fun _ => 0) measurable_const
        (Filter.Eventually.of_forall (fun _ => by simpa using radius_nonneg))
    rw [← integral_sub' (response_integrable offset hoffset hbound) reference,
      ← integral_sub ((response_integrable offset hoffset hbound).sub reference)
        (product_integrable offset hoffset hbound),
      ← Real.norm_eq_abs, ← integral_const_mul (radius^2 / 2)]
    apply norm_integral_le_of_norm_le (cap_integrable.const_mul _)
    filter_upwards [curvature, hbound] with y hc hb
    have hlocal := hc.2 (offset y) hb
    have hcap : 0 ≤ curvatureCap y :=
      (abs_nonneg _).trans (hlocal.2 time Set.left_mem_uIcc)
    have hsq : (offset y)^2 ≤ radius^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (offset y)) hb 2
    change ‖localResponse y (time + offset y) - localResponse y time -
      offset y * deriv (localResponse y) time‖ ≤ radius^2 / 2 * curvatureCap y
    rw [Real.norm_eq_abs]
    exact (scalar_residual _ _ _ _ hc.1 hlocal.1 hlocal.2).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by norm_num)) hcap)

end D5.S3.ConceptDynamics.Experiment.RetardedSpatialTiming
