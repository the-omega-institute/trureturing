/- GID: D5/S3/ConceptDynamics/Experiment/RetardedTidalTiming
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Experiment/RetardedTidalTiming
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite signed acquisition of a retarded tide under spatial timing errors. -/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! A timing bound for a fixed detector with a finite signed temporal filter. -/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace D5.S3.ConceptDynamics.Experiment.RetardedTidalTiming

/-- Sample the retarded spatial integral at each lag and apply the signed acquisition taps. -/
noncomputable def readout {Y J : Type*} [MeasurableSpace Y] [Fintype J]
    (μ : Measure Y) (pathWeight travel : Y → ℝ) (tap lag : J → ℝ)
    (gain : ℝ) (crossAcceleration : Y → ℝ → ℝ) (time : ℝ) : ℝ :=
  gain * ∑ j, tap j * ∫ y, pathWeight y * crossAcceleration y (time - lag j - travel y) ∂μ

/-- A spatial timing error is bounded by its derivative-weighted retarded integral.
A common error translates the entire filtered response. The derivative control is local to the
segments traversed by the timing error at the chosen observation time and filter lags. -/
theorem timing_error {Y J : Type*} [MeasurableSpace Y] [Fintype J]
    (μ : Measure Y) (pathWeight travel offset envelope : Y → ℝ) (tap lag : J → ℝ)
    (gain : ℝ) (crossAcceleration crossSlope : Y → ℝ → ℝ) (time : ℝ)
    (weight_nonneg : ∀ᵐ y ∂μ, 0 ≤ pathWeight y)
    (slope_bound : ∀ᵐ y ∂μ, ∀ j s,
      s ∈ Set.uIcc (time - lag j - travel y) (time - lag j - travel y - offset y) →
      HasDerivAt (crossAcceleration y) (crossSlope y s) s ∧ |crossSlope y s| ≤ envelope y)
    (reference_integrable : ∀ j,
      Integrable (fun y => pathWeight y * crossAcceleration y (time - lag j - travel y)) μ)
    (shifted_integrable : ∀ j,
      Integrable (fun y =>
        pathWeight y * crossAcceleration y (time - lag j - travel y - offset y)) μ)
    (budget_integrable : Integrable (fun y => pathWeight y * envelope y * |offset y|) μ) :
    (∀ common : ℝ, (∀ y, offset y = common) →
      readout μ pathWeight travel tap lag gain (fun y s => crossAcceleration y (s - offset y))
          time =
        readout μ pathWeight travel tap lag gain crossAcceleration (time - common)) ∧
    |readout μ pathWeight travel tap lag gain (fun y s => crossAcceleration y (s - offset y)) time -
        readout μ pathWeight travel tap lag gain crossAcceleration time| ≤
      |gain| * (∑ j, |tap j|) * ∫ y, pathWeight y * envelope y * |offset y| ∂μ := by
  constructor
  · intro common hcommon
    unfold readout
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply integral_congr_ae
    filter_upwards [] with y
    rw [hcommon y, show time - lag j - travel y - common =
      time - common - lag j - travel y by ring]
  · let budget := ∫ y, pathWeight y * envelope y * |offset y| ∂μ
    have singleTap (j : J) :
        |(∫ y, pathWeight y * crossAcceleration y (time - lag j - travel y - offset y) ∂μ) -
         (∫ y, pathWeight y * crossAcceleration y (time - lag j - travel y) ∂μ)| ≤ budget := by
      rw [← integral_sub (shifted_integrable j) (reference_integrable j), ← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le budget_integrable
      filter_upwards [weight_nonneg, slope_bound] with y hweight hslope
      let start := time - lag j - travel y
      let finish := start - offset y
      have hmean : |crossAcceleration y finish - crossAcceleration y start| ≤
          envelope y * |offset y| := by
        have h := (convex_Icc (min start finish) (max start finish)).norm_image_sub_le_of_norm_deriv_le
          (f := crossAcceleration y) (𝕜 := ℝ)
          (fun s hs => (hslope j s hs).1.differentiableAt)
          (fun s hs => by rw [(hslope j s hs).1.deriv, Real.norm_eq_abs]; exact (hslope j s hs).2)
          (show start ∈ Set.uIcc start finish from Set.left_mem_uIcc)
          (show finish ∈ Set.uIcc start finish from Set.right_mem_uIcc)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, show finish - start = -offset y by
          dsimp [finish]; ring, abs_neg] at h
        exact h
      change ‖pathWeight y * crossAcceleration y finish -
        pathWeight y * crossAcceleration y start‖ ≤ pathWeight y * envelope y * |offset y|
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hweight, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmean hweight
    let shifted j := ∫ y, pathWeight y * crossAcceleration y (time - lag j - travel y - offset y) ∂μ
    let reference j := ∫ y, pathWeight y * crossAcceleration y (time - lag j - travel y) ∂μ
    change |gain * (∑ j, tap j * shifted j) - gain * (∑ j, tap j * reference j)| ≤
      |gain| * (∑ j, |tap j|) * budget
    rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg gain)
    calc
      _ ≤ ∑ j, |tap j * shifted j - tap j * reference j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |tap j| * budget := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (singleTap j) (abs_nonneg (tap j))
      _ = _ := Finset.sum_mul .. |>.symm

end D5.S3.ConceptDynamics.Experiment.RetardedTidalTiming
