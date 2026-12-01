/- GID: D5/S3/Analytic/ShiftedXiPoisson/HalfPlanePoissonEnergy
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/HalfPlanePoissonEnergy
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Poisson boundary energy of bounded holomorphic maps. -/

import D5.S3.Analytic.Characterizations.ShiftedHerglotzCriterion
import D5.S3.Weil.TestFunctions.WhiteToHaarIdentity
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Probability.Distributions.Cauchy

/-! Boundary energy for the Cauchy law on the real line. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy

open Complex
open D5.S3.Analytic.Characterizations.ShiftedHerglotzCriterion
open D5.S3.Weil.TestFunctions.WhiteToHaarIdentity

noncomputable section

private def upperDiskMap (a : ℝ) (z : ℂ) : ℂ :=
  shiftedCayleyTransform a⁻¹ (-z)

private theorem im_upperDiskMap_pos {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (upperDiskMap a z).im := by
  apply (shifted_cayley_positive_imaginary_part a⁻¹ (-z) (inv_pos.mpr ha)).mpr
  simpa only [norm_neg] using hz

private theorem upperDiskMap_zero (a : ℝ) : upperDiskMap a 0 = Complex.I * a := by
  simp [upperDiskMap, shiftedCayleyTransform, div_eq_mul_inv]

private theorem upperDiskMap_cayleyCircle {a : ℝ} (ha : 0 < a) (t : ℝ) :
    upperDiskMap a (cayleyCircle a ha.ne' t : ℂ) = -(t : ℂ) := by
  let d : ℂ := (t : ℂ) - I * a
  have hd : d ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [d, Complex.mul_im] at hi
    exact ha.ne' (by linarith)
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hC : (cayleyCircle a ha.ne' t : ℂ) = ((t : ℂ) + I * a) / d := by
    change (starRingEnd ℂ) ((t : ℂ) - I * a) / ((t : ℂ) - I * a) = _
    simp [d, map_mul, sub_eq_add_neg]
  rw [upperDiskMap, hC, shiftedCayleyTransform, Complex.ofReal_inv]
  have hp : 1 + -(((t : ℂ) + I * a) / d) = (-2 * I * a) / d := by
    dsimp [d] at *
    field_simp [hd]
    ring
  have hm : 1 - -(((t : ℂ) + I * a) / d) = (2 * t) / d := by
    dsimp [d] at *
    field_simp [hd]
    ring
  rw [hp, hm]
  field_simp [hd, hac, hI]


private theorem radial_mean {a r : ℝ} (ha : 0 < a) (hr : |r| < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) :
    Real.circleAverage (fun z => f (upperDiskMap a z)) 0 r = f (I * a) := by
  have hm : Set.MapsTo (upperDiskMap a) (Metric.ball (0 : ℂ) 1) {z : ℂ | 0 < z.im} := by
    intro z hz
    exact im_upperDiskMap_pos ha (by simpa using hz)
  have hd : DifferentiableOn ℂ (upperDiskMap a) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      rintro rfl
      simp at hz
    apply DifferentiableAt.differentiableWithinAt
    unfold upperDiskMap shiftedCayleyTransform
    have hden : 1 + -z ≠ 0 := by
      rw [← sub_eq_add_neg, sub_ne_zero]
      exact Ne.symm hz1
    fun_prop
  have hc : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr
  simpa [Function.comp_def, upperDiskMap_zero] using ((hf.comp hd hm).diffContOnCl_ball hc).circleAverage


open MeasureTheory
open D5.S3.Weil.Budget.FullCirclePrimalAttainment (normalizedCircleHaar)

noncomputable local instance circleMeasurable : MeasurableSpace Circle := borel Circle
local instance circleBorel : BorelSpace Circle := ⟨rfl⟩

private theorem haar_radial_mean (g : ℂ → ℂ) (r : ℝ)
    (hg : Continuous (fun w : Circle => g ((r : ℂ) * (w : ℂ)))) :
    (∫ w : Circle, g ((r : ℂ) * (w : ℂ))
      ∂((normalizedCircleHaar : FiniteMeasure Circle) : Measure Circle)) =
      Real.circleAverage g 0 r := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  rw [normalizedCircleHaar, FiniteMeasure.toMeasure_map,
    MeasureTheory.integral_map AddCircle.homeomorphCircle'.continuous.measurable.aemeasurable
      hg.aestronglyMeasurable]
  change (∫ w : AddCircle (2 * Real.pi),
    g ((r : ℂ) * (AddCircle.homeomorphCircle' w : ℂ)) ∂AddCircle.haarAddCircle) = _
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage _ 0,
    zero_add, Real.circleAverage_def]
  simp only [AddCircle.homeomorphCircle'_apply_mk, circleMap_zero, Circle.coe_exp]


open ProbabilityTheory
open scoped ENNReal

private theorem cayley_cauchy_map (a : NNReal) (ha : 0 < a) :
    Measure.map (cayleyCircle (a : ℝ) (by exact_mod_cast ha.ne'))
      (cauchyMeasure 0 a) =
      ((normalizedCircleHaar : FiniteMeasure Circle) : Measure Circle) := by
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  let d : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((t ^ 2 + (a : ℝ) ^ 2)⁻¹)
  have hd : Measurable d := by fun_prop
  have hh := (white_to_haar_identity a hA (ENNReal.ofReal (2 * (a : ℝ))) 0).2.1
  rw [resolventCompactification, normalizedLebesgueSpectrum, smul_smul,
    withDensity_smul_measure, ← withDensity_smul _ hd] at hh
  change Measure.map (cayleyCircle (a : ℝ) hA.ne')
    (volume.withDensity ((ENNReal.ofReal (2 * (a : ℝ)) *
      ENNReal.ofReal (1 / (2 * Real.pi))) • d)) = _ at hh
  have hnorm : ENNReal.ofReal (2 * (a : ℝ)) *
      ENNReal.ofReal (1 / (2 * (a : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [mul_one_div_cancel (by positivity : 2 * (a : ℝ) ≠ 0), ENNReal.ofReal_one]
  rw [hnorm, one_smul] at hh
  rw [cauchyMeasure_of_scale_ne_zero 0 ha.ne']
  convert hh using 3
  funext t
  simp only [cauchyPDF_def, cauchyPDFReal_def, sub_zero, Pi.smul_apply, smul_eq_mul, d]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring


open Filter Set
open scoped Topology

private theorem upperDiskMap_continuousAt (a : ℝ) {z : ℂ} (hz : z ≠ 1) :
    ContinuousAt (upperDiskMap a) z := by
  unfold upperDiskMap shiftedCayleyTransform
  have hden : 1 + -z ≠ 0 := by
    rw [← sub_eq_add_neg, sub_ne_zero]
    exact Ne.symm hz
  fun_prop

private def radius (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private theorem radius_nonnegative (n : ℕ) : 0 ≤ radius n := by
  unfold radius
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem radius_lt_one (n : ℕ) : radius n < 1 := by
  unfold radius
  exact sub_lt_self _ (by positivity)

private theorem radius_tendsto : Tendsto radius atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  unfold radius
  simpa only [sub_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub h

private theorem radial_limit_on_real_line
    {a : ℝ} (ha : 0 < a) {f : ℂ → ℂ}
    (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im}) (t : ℝ) :
    Tendsto (fun n : ℕ => f (upperDiskMap a ((radius n : ℂ) *
      (cayleyCircle a ha.ne' t : ℂ)))) atTop (𝓝 (f (-(t : ℂ)))) := by
  let w : ℂ := cayleyCircle a ha.ne' t
  have hw : ‖w‖ = 1 := Circle.norm_coe _
  have hw1 : w ≠ 1 := by
    intro he
    have hb := upperDiskMap_cayleyCircle ha t
    change upperDiskMap a w = -(t : ℂ) at hb
    rw [he] at hb
    have hz : upperDiskMap a 1 = 0 := by simp [upperDiskMap, shiftedCayleyTransform]
    rw [hz, eq_neg_iff_add_eq_zero, zero_add] at hb
    have ht : t = 0 := Complex.ofReal_eq_zero.mp hb
    subst t
    change (cayleyCircle a ha.ne' 0 : ℂ) = 1 at he
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    change (starRingEnd ℂ) ((0 : ℝ) - I * a) / ((0 : ℝ) - I * a) = _ at he
    simp [ha'] at he
    norm_num at he
  have hscale : Tendsto (fun n => (radius n : ℂ) * w) atTop (𝓝 w) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp radius_tendsto).mul_const w
  have hlimit := (upperDiskMap_continuousAt a hw1).tendsto.comp hscale
  rw [show upperDiskMap a w = -(t : ℂ) from upperDiskMap_cayleyCircle ha t] at hlimit
  have hwithin : Tendsto (fun n => upperDiskMap a ((radius n : ℂ) * w)) atTop
      (𝓝[{z : ℂ | 0 ≤ z.im}] (-(t : ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hlimit, Filter.Eventually.of_forall fun n => ?_⟩
    apply (im_upperDiskMap_pos ha ?_).le
    simpa [norm_mul, hw, abs_of_nonneg (radius_nonnegative n)] using radius_lt_one n
  exact (hf (-(t : ℂ)) (by simp : -(t : ℂ) ∈ {z : ℂ | 0 ≤ z.im})).tendsto.comp hwithin


private theorem continuous_cayleyCircle {a : ℝ} (ha : 0 < a) :
    Continuous (cayleyCircle a ha.ne') := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ℝ => (starRingEnd ℂ) ((t : ℂ) - I * a) / ((t : ℂ) - I * a))
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t hz
  exact ha.ne' (by
    have hi := congrArg Complex.im hz
    simp [Complex.mul_im] at hi
    linarith)

private theorem cauchy_radial_mean (a : NNReal) (ha : 0 < a)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (r : ℝ) (hr : |r| < 1) :
    (∫ t : ℝ, f (upperDiskMap (a : ℝ) ((r : ℂ) *
      (cayleyCircle (a : ℝ) (by exact_mod_cast ha.ne') t : ℂ))) ∂cauchyMeasure 0 a) =
      f (I * (a : ℝ)) := by
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  let g : ℂ → ℂ := fun z => f (upperDiskMap a z)
  let h : Circle → ℂ := fun w => g ((r : ℂ) * (w : ℂ))
  have hradial (w : Circle) : ‖(r : ℂ) * (w : ℂ)‖ < 1 := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
      using hr
  have hcont_map : Continuous (fun w : Circle => upperDiskMap a ((r : ℂ) * (w : ℂ))) := by
    apply continuous_iff_continuousAt.2
    intro w
    apply (upperDiskMap_continuousAt a ?_).comp
    · fun_prop
    · intro he
      have hw := hradial w
      rw [he, norm_one] at hw
      exact (lt_irrefl _ hw)
  have hc : Continuous h :=
    hf.continuousOn.comp_continuous hcont_map fun w => im_upperDiskMap_pos hA (hradial w)
  change (∫ t : ℝ, h (cayleyCircle a hA.ne' t) ∂cauchyMeasure 0 a) = _
  rw [← MeasureTheory.integral_map
    (continuous_cayleyCircle hA).measurable.aemeasurable hc.aestronglyMeasurable,
    cayley_cauchy_map a ha, haar_radial_mean g r hc]
  exact radial_mean hA hr hf


private theorem cauchy_boundary_mean_reflected (a : NNReal) (ha : 0 < a)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hbound : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ 1) :
    (∫ t : ℝ, f (-(t : ℂ)) ∂cauchyMeasure 0 a) = f (I * (a : ℝ)) := by
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  let p : ℕ → ℝ → ℂ := fun n t => upperDiskMap a
    ((radius n : ℂ) * (cayleyCircle a hA.ne' t : ℂ))
  have hr (n : ℕ) : |radius n| < 1 := by
    rw [abs_of_nonneg (radius_nonnegative n)]
    exact radius_lt_one n
  have hn (n : ℕ) (t : ℝ) : ‖(radius n : ℂ) * (cayleyCircle a hA.ne' t : ℂ)‖ < 1 := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
      using hr n
  have hmap (n : ℕ) (t : ℝ) : 0 < (p n t).im :=
    im_upperDiskMap_pos hA (hn n t)
  have hp (n : ℕ) : Continuous (p n) := by
    apply continuous_iff_continuousAt.2
    intro t
    have hcont := (continuous_cayleyCircle hA).continuousAt (x := t)
    apply (upperDiskMap_continuousAt a ?_).comp
    · exact continuousAt_const.mul (continuous_subtype_val.continuousAt.comp hcont)
    · intro he
      have hh := hn n t
      rw [he, norm_one] at hh
      exact lt_irrefl _ hh
  have ht := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := cauchyMeasure 0 a) (F := fun n t => f (p n t))
      (f := fun t : ℝ => f (-(t : ℂ))) (fun _ => 1)
      (fun n => (hf.continuousOn.comp_continuous (hp n) (hmap n)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => Filter.Eventually.of_forall fun t => hbound _ (hmap n t).le)
      (Filter.Eventually.of_forall (radial_limit_on_real_line hA hc))
  refine tendsto_nhds_unique (ht.congr ?_) tendsto_const_nhds
  intro n
  exact cauchy_radial_mean a ha hf (radius n) (hr n)


private theorem cauchy_reflection (a : NNReal) (ha : 0 < a) (g : ℝ → ℂ) :
    (∫ t : ℝ, g (-t) ∂cauchyMeasure 0 a) = ∫ t : ℝ, g t ∂cauchyMeasure 0 a := by
  have hpdf : ∀ᵐ t : ℝ ∂volume, cauchyPDF 0 a t < ∞ :=
    Filter.Eventually.of_forall fun t => ENNReal.ofReal_lt_top
  rw [cauchyMeasure_of_scale_ne_zero 0 ha.ne',
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 a) hpdf,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 a) hpdf]
  calc
    (∫ t : ℝ, (cauchyPDF 0 a t).toReal • g (-t)) =
        ∫ t : ℝ, (fun s => (cauchyPDF 0 a s).toReal • g s) (-t) := by
      apply integral_congr_ae
      filter_upwards with t
      simp [cauchyPDF_def, cauchyPDFReal_def]
    _ = _ := by
      exact integral_neg_eq_self (μ := (volume : Measure ℝ))
        (fun s : ℝ => (cauchyPDF 0 a s).toReal • g s)

private theorem cauchy_boundary_mean (a : NNReal) (ha : 0 < a)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hbound : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ 1) :
    (∫ t : ℝ, f (t : ℂ) ∂cauchyMeasure 0 a) = f (I * (a : ℝ)) := by
  rw [← cauchy_reflection a ha (fun t : ℝ => f (t : ℂ))]
  simpa only [ofReal_neg] using cauchy_boundary_mean_reflected a ha hf hc hbound


/-- The centered Cauchy measure gives the Poisson boundary energy at positive height.
The term involving the boundary norm vanishes for unit-modulus boundary values. -/
theorem cauchy_poisson_energy (a : NNReal) (ha : 0 < a)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hbound : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ 1) :
    (∫ t : ℝ, ‖1 - f (t : ℂ)‖ ^ 2 ∂cauchyMeasure 0 a) =
      2 * (1 - (f (I * (a : ℝ))).re) -
        (∫ t : ℝ, (1 - ‖f (t : ℂ)‖ ^ 2) ∂cauchyMeasure 0 a) := by
  let H : ℝ → ℂ := fun t => f (t : ℂ)
  have hH : Continuous H := hc.comp_continuous Complex.continuous_ofReal (fun t => by simp)
  have hnorm (t : ℝ) : ‖H t‖ ≤ 1 := hbound _ (by simp)
  have hInt : Integrable H (cauchyMeasure 0 a) :=
    (integrable_const (1 : ℝ)).mono' hH.aestronglyMeasurable (ae_of_all _ hnorm)
  have hRe : Integrable (fun t => (H t).re) (cauchyMeasure 0 a) :=
    Complex.reCLM.integrable_comp hInt
  have hsq : Integrable (fun t => ‖H t‖ ^ 2) (cauchyMeasure 0 a) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (H t), hnorm t])
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) (cauchyMeasure 0 a) :=
    integrable_const _
  have hReMean : (∫ t : ℝ, (H t).re ∂cauchyMeasure 0 a) = (f (I * (a : ℝ))).re := by
    have hh := congrArg Complex.re (cauchy_boundary_mean a ha hf hc hbound)
    simpa only [H, ← RCLike.re_eq_complex_re, ← integral_re hInt] using hh
  change (∫ t : ℝ, ‖1 - H t‖ ^ 2 ∂cauchyMeasure 0 a) = _
  have heq (t : ℝ) : ‖1 - H t‖ ^ 2 = 2 * (1 - (H t).re) - (1 - ‖H t‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  simp_rw [heq]
  have hfirst : Integrable (fun t : ℝ => 2 * (1 - (H t).re)) (cauchyMeasure 0 a) :=
    (hone.sub hRe).const_mul 2
  have hsecond : Integrable (fun t : ℝ => 1 - ‖H t‖ ^ 2) (cauchyMeasure 0 a) := hone.sub hsq
  rw [integral_sub hfirst hsecond, integral_const_mul]
  have hsplit : (∫ t : ℝ, (1 - (H t).re) ∂cauchyMeasure 0 a) =
      (∫ t : ℝ, (1 : ℝ) ∂cauchyMeasure 0 a) - (∫ t : ℝ, (H t).re ∂cauchyMeasure 0 a) :=
    integral_sub hone hRe
  rw [hsplit, integral_const, hReMean]
  simp [H]


end

end D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy
