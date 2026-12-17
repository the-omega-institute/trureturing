/- GID: D5/S3/Analytic/Fourier/CauchyWindowTraceSquare
   generality: I
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyWindowTraceSquare
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact squared-kernel integral on the normalized physical Cauchy window. -/

import D5.S3.Analytic.Fourier.CauchyWindowOperator
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The second kernel moment on the physical probability window. -/

noncomputable section

open MeasureTheory Set intervalIntegral

namespace D5.S3.Analytic.Fourier.CauchyWindowTraceSquare

open CauchyWindowOperator

private theorem integral_arctan_from_zero (A : ℝ) :
    (∫ t in (0 : ℝ)..A, Real.arctan t) =
      A * Real.arctan A - Real.log (1 + A ^ 2) / 2 := by
  have h := intervalIntegral.integral_deriv_mul_eq_sub
    (u := fun t : ℝ => t) (v := Real.arctan)
    (u' := fun _ => 1) (v' := fun t => (1 + t ^ 2)⁻¹)
    (a := 0) (b := A) (fun t _ => hasDerivAt_id t)
    (fun t _ => by simpa only [one_div] using Real.hasDerivAt_arctan t)
    (continuous_const.intervalIntegrable 0 A)
    (((continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => by change (1 + t ^ 2 : ℝ) ≠ 0; positivity)).intervalIntegrable 0 A)
  simp only [one_mul, zero_mul, sub_zero] at h
  have hi : Continuous (fun t : ℝ => t * (1 + t ^ 2)⁻¹) :=
    continuous_id.mul ((continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => by change (1 + t ^ 2 : ℝ) ≠ 0; positivity))
  rw [intervalIntegral.integral_add (Real.continuous_arctan.intervalIntegrable 0 A) (hi.intervalIntegrable 0 A)] at h
  have hl := integral_id_div_sq_add_sq (a := 0) (b := A) (c := 1) one_ne_zero
  norm_num [div_eq_mul_inv] at hl
  rw [hl] at h
  linarith

private theorem window_integral (A : ℝ) (hA : 0 < A) :
    (∫ p : ℝ × ℝ, (1 + ((p.1 - p.2) / 2) ^ 2)⁻¹
      ∂((physicalMeasure A).prod (physicalMeasure A))) =
        2 * Real.arctan A / A - Real.log (1 + A ^ 2) / A ^ 2 := by
  let f : ℝ × ℝ → ℝ := fun p => (1 + ((p.1 - p.2) / 2) ^ 2)⁻¹
  have hf : Continuous f := (by
    dsimp [f]
    exact (continuous_const.add (((continuous_fst.sub continuous_snd).div_const 2).pow 2)).inv₀
      (fun p => by change (1 + ((p.1 - p.2) / 2) ^ 2 : ℝ) ≠ 0; positivity))
  have hi : Integrable f ((volume.restrict (Icc (-A) A)).prod
      (volume.restrict (Icc (-A) A))) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hab : -A ≤ A := by linarith
  have hrow (x : ℝ) :
      (∫ y in Icc (-A) A, f (x, y)) =
        2 * (Real.arctan ((x + A) / 2) - Real.arctan ((x - A) / 2)) := by
    rw [integral_Icc_eq_integral_Ioc, ← integral_of_le hab]
    change (∫ y in -A..A, (1 + ((x - y) / 2) ^ 2)⁻¹) = _
    simp_rw [sub_div]
    rw [integral_comp_sub_div (fun t : ℝ => (1 + t ^ 2)⁻¹) (by norm_num : (2 : ℝ) ≠ 0),
      integral_inv_one_add_sq, smul_eq_mul, ← sub_div, ← sub_div, sub_neg_eq_add]
  have hp : (∫ x in -A..A, Real.arctan ((x + A) / 2)) =
      2 * (∫ t in (0 : ℝ)..A, Real.arctan t) := by
    simp_rw [add_div]
    rw [integral_comp_div_add Real.arctan (by norm_num : (2 : ℝ) ≠ 0), smul_eq_mul]
    congr 2 <;> ring
  have hm : (∫ x in -A..A, Real.arctan ((x - A) / 2)) =
      -(2 * (∫ t in (0 : ℝ)..A, Real.arctan t)) := by
    calc
      _ = ∫ x in -A..A, -Real.arctan ((-x + A) / 2) := by
        apply integral_congr
        intro x _
        change Real.arctan ((x - A) / 2) = -Real.arctan ((-x + A) / 2)
        rw [← Real.arctan_neg]
        congr 1
        ring
      _ = _ := by
        rw [intervalIntegral.integral_neg]
        have h := integral_comp_neg (fun x => Real.arctan ((x + A) / 2))
          (a := -A) (b := A)
        rw [neg_neg] at h
        rw [h, hp]
  change (∫ p, f p ∂((physicalMeasure A).prod (physicalMeasure A))) = _
  rw [physicalMeasure, Measure.prod_smul_left, Measure.prod_smul_right,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * A)), smul_eq_mul, smul_eq_mul,
    integral_prod f hi]
  simp_rw [hrow]
  rw [integral_Icc_eq_integral_Ioc, ← integral_of_le hab, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub, hp, hm, integral_arctan_from_zero]
  · field_simp
    ring
  · exact (Real.continuous_arctan.comp ((continuous_id.add continuous_const).div_const 2)).intervalIntegrable _ _
  · exact (Real.continuous_arctan.comp ((continuous_id.sub continuous_const).div_const 2)).intervalIntegrable _ _

/-- Both the real Cauchy profile and the squared norm of the complex physical kernel
have the same explicitly normalized product-window integral. -/
theorem physical_window_kernel_sq_integral {A : ℝ} (hA : 0 < A) :
    (∫ p : ℝ × ℝ, (1 + ((p.1 - p.2) / 2) ^ 2)⁻¹
      ∂((physicalMeasure A).prod (physicalMeasure A))) =
        2 * Real.arctan A / A - Real.log (1 + A ^ 2) / A ^ 2 ∧
    (∫ p : ℝ × ℝ, ‖(1 - Complex.I * (((p.1 - p.2) / 2 : ℝ) : ℂ))⁻¹‖ ^ 2
      ∂((physicalMeasure A).prod (physicalMeasure A))) =
        2 * Real.arctan A / A - Real.log (1 + A ^ 2) / A ^ 2 := by
  refine ⟨window_integral A hA, ?_⟩
  convert window_integral A hA using 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with p
  rw [Complex.sq_norm, Complex.normSq_inv, Complex.normSq_apply]
  congr 1
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, pow_two]

end D5.S3.Analytic.Fourier.CauchyWindowTraceSquare
