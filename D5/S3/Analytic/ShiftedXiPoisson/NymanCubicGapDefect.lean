/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.Prod]
   utility: none
   digest: The integrated residual after subtraction of the first exponential term. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass

/-! One integration in the exponential parameter gives the cubic half-line moment. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect

open MeasureTheory Set
open D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass (integral_deficit)

private noncomputable def deficit (t u : ℝ) : ℝ :=
  1 - Real.exp (-t / u ^ 2)

private theorem integrated_parameter_deficit {y u : ℝ} (hy : 0 ≤ y) (hu : 0 < u) :
    y - u ^ 2 * deficit y u = ∫ t in Ioc 0 y, deficit t u := by
  have hderiv (t : ℝ) : HasDerivAt
      (fun x : ℝ => x + u ^ 2 * Real.exp (-x / u ^ 2)) (deficit t u) t := by
    convert (hasDerivAt_id t).add
      (((hasDerivAt_id t).neg.div_const (u ^ 2)).exp.const_mul (u ^ 2)) using 1
    · rfl
    · simp only [deficit, id_eq, Pi.neg_apply]
      field_simp [hu.ne']
      <;> ring
  have hint : IntervalIntegrable (fun t => deficit t u) volume 0 y := by
    have hcont : Continuous (fun t => deficit t u) := by
      unfold deficit
      fun_prop
    exact hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
  unfold deficit
  simp only [neg_zero, zero_div, Real.exp_zero, zero_add]
  ring

private theorem deficit_nonneg {t u : ℝ} (ht : 0 ≤ t) : 0 ≤ deficit t u := by
  unfold deficit
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg u)))

private theorem deficit_bound {t u : ℝ} (hu : 0 < u) :
    deficit t u ≤ (1 + t) * (1 + u ^ 2)⁻¹ := by
  have h₁ : deficit t u ≤ 1 :=
    sub_le_self _ (Real.exp_pos _).le
  have h₂ : deficit t u * u ^ 2 ≤ t := by
    apply (le_div_iff₀ (sq_pos_of_pos hu)).mp
    unfold deficit
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(t / u ^ 2))]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)]
  linear_combination h₁ + h₂

private theorem deficit_integrable {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (deficit t) (Ioi 0) := by
  refine (integrable_inv_one_add_sq.const_mul (1 + t)).integrableOn.mono' ?_ ?_
  · have hm : Measurable (deficit t) := by unfold deficit; fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (deficit_nonneg ht)]
    exact deficit_bound hu

private theorem integrated_subtracted_deficit (y : ℝ) (hy : 0 ≤ y) :
    (∫ u : ℝ in Ioi 0, (y - u ^ 2 * deficit y u)) =
      √Real.pi * (y ^ (3 / 2 : ℝ) / (3 / 2)) := by
  let mt := (volume : Measure ℝ).restrict (Ioc 0 y)
  let mu := (volume : Measure ℝ).restrict (Ioi 0)
  let f : ℝ × ℝ → ℝ := fun tu => deficit tu.1 tu.2
  have hfmeas : Measurable f := by unfold f deficit; fun_prop
  have hval : ∀ᵐ t ∂mt, (∫ u, f (t, u) ∂mu) = √(Real.pi * t) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact integral_deficit t ht.1.le
  have hnorm : ∀ᵐ t ∂mt, (∫ u, ‖f (t, u)‖ ∂mu) = √(Real.pi * t) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc, hval] with t ht h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun u =>
      Real.norm_of_nonneg (deficit_nonneg ht.1.le))
  have hcont : Continuous (fun t : ℝ => √(Real.pi * t)) := by fun_prop
  have hg : Integrable (fun t : ℝ => √(Real.pi * t)) mt :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf : Integrable f (mt.prod mu) := by
    refine (integrable_prod_iff hfmeas.aestronglyMeasurable).mpr
      ⟨?_, hg.congr (Filter.EventuallyEq.symm hnorm)⟩
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact deficit_integrable ht.1.le
  calc
    (∫ u : ℝ in Ioi 0, (y - u ^ 2 * deficit y u)) =
        ∫ u, ∫ t, f (t, u) ∂mt ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      exact integrated_parameter_deficit hy hu
    _ = ∫ t, ∫ u, f (t, u) ∂mu ∂mt := (integral_integral_swap hf).symm
    _ = ∫ t in Ioc 0 y, √(Real.pi * t) := integral_congr_ae hval
    _ = _ := by
      simp_rw [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_eq_rpow]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hy,
        integral_rpow (Or.inl (by norm_num))]
      norm_num

end D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect
