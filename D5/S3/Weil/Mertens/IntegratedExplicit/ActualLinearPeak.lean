/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ActualLinearPeak
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ActualLinearPeak
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Affine upper bounds on arbitrary positive tails of the actual arithmetic kernel force RH. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.WholeFormula
import D5.S3.Weil.Mertens.IntegratedExplicit.ActualKernelLocalPositivity
import D5.S3.Analytic.Laplace.NonnegativeBoundary
import D5.S3.Analytic.ShiftedXiPoisson.ShiftedPoissonSemigroup
import D5.S3.Weil.Probability.AnalyticLogarithmicContinuation
import D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! Positive-tail transforms of the literal complete arithmetic kernel. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open D5.S3.Zeros.CompletedZeta
open D5.S3.Zeros.Endpoints.FirstLiCoefficientNormalization
open D5.S3.Zeros.Endpoints.XiEndpointValues
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Analytic.ShiftedXiPoisson.ShiftedPoissonSemigroup
open scoped Topology ENNReal

namespace D5.S3.Weil.Mertens.IntegratedExplicit

private def linearCutoff : ℝ := Real.log 10000
private def linearKernel (t : ℝ) : ℝ := Real.exp (-t / 2) * (actualH t).re
private def linearDensity (a b t : ℝ) : ℝ := a * t + b - linearKernel t
private def linearTail (tau a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ici tau)).withDensity (fun t => ENNReal.ofReal (linearDensity a b t))
private def shiftedXi (z : ℂ) : ℂ := xiReading (z + 1 / 2)
private def linearNumerator (z : ℂ) : ℂ :=
  (firstLiMass : ℂ) * z - deriv shiftedXi z / shiftedXi z
private def linearQuotient (z : ℂ) : ℂ :=
  dslope linearNumerator (1 / 2) z / (z + 1 / 2)
private def linearU : Set ℂ := {z | 0 < z.re ∧ shiftedXi z ≠ 0}

private theorem linearCutoff_pos : 0 < linearCutoff :=
  Real.log_pos (by norm_num)

private theorem linearKernel_continuous : Continuous linearKernel := by
  exact (show Continuous (fun t : ℝ => Real.exp (-t / 2)) by fun_prop).mul
    (Complex.continuous_re.comp actualH_continuous)

private theorem linearDensity_continuous (a b : ℝ) : Continuous (linearDensity a b) := by
  exact (show Continuous (fun t : ℝ => a * t + b) by fun_prop).sub
    linearKernel_continuous

private theorem linearKernel_arithmetic {t : ℝ} (ht : 0 < t) :
    linearKernel t = Real.exp (-t / 2) *
      (D5.S3.Arith.Robin.CompleteMertensPeak.U (Real.exp t) -
        Real.log (2 * Real.pi) + trivialT t) := by
  rw [linearKernel, actual_integrated_explicit_formula ht, Complex.ofReal_re]

private theorem shiftedXi_differentiable : Differentiable ℂ shiftedXi :=
  xi_reading_differentiable.comp (differentiable_id.add_const _)

private theorem shiftedXi_deriv (z : ℂ) : deriv shiftedXi z = deriv xiReading (z + 1 / 2) := by
  exact deriv_comp_add_const xiReading (1 / 2 : ℂ) z

private theorem shiftedXi_half : shiftedXi (1 / 2) = (1 / 2 : ℂ) := by
  norm_num [shiftedXi, xi_reading_endpoint_values.2]

private theorem linearNumerator_half : linearNumerator (1 / 2) = 0 := by
  rw [linearNumerator, shiftedXi_deriv]
  rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num]
  rw [show shiftedXi (1 / 2) = xiReading 1 by
    change xiReading ((1 / 2 : ℂ) + 1 / 2) = xiReading 1
    congr 1; norm_num]
  rw [first_li_coefficient_normalization.1]
  dsimp [firstLiMass]
  push_cast
  ring

private theorem linearU_open : IsOpen linearU := by
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_ne_fun shiftedXi_differentiable.continuous continuous_const)

private theorem linearU_real (t : ℝ) (ht : 0 < t) : (t : ℂ) ∈ linearU := by
  refine ⟨by simpa using ht, ?_⟩
  intro hzero
  have hz := (xiReading_eq_zero_iff_nontrivial ((t : ℂ) + 1 / 2)).mp hzero
  have hh := actual_height_gt_ten ((t : ℂ) + 1 / 2) (by
    simpa only [Zeta23.IsNontrivialZero, D5.S3.Weil.ZeroSum.IsNontrivialZero,
      D5.S3.Weil.Convention.classicalZeta] using hz)
  norm_num at hh

private theorem linearNumerator_differentiable : DifferentiableOn ℂ linearNumerator linearU := by
  intro z hz
  exact ((differentiableAt_const _).mul differentiableAt_id).sub
    (((shiftedXi_differentiable.analyticAt z).deriv.differentiableAt).div
      (shiftedXi_differentiable z) hz.2) |>.differentiableWithinAt

private theorem linearQuotient_differentiable : DifferentiableOn ℂ linearQuotient linearU := by
  have hc : (1 / 2 : ℂ) ∈ linearU := by
    convert linearU_real (1 / 2) (by norm_num) using 1; norm_num
  have hd := (Complex.differentiableOn_dslope (c := (1 / 2 : ℂ))
    (linearU_open.mem_nhds hc)).mpr linearNumerator_differentiable
  intro z hz
  exact (hd z hz).div
    (show DifferentiableAt ℂ (fun w : ℂ => w + 1 / 2) z by fun_prop).differentiableWithinAt
    (by
      intro h
      have he := congrArg Complex.re h
      norm_num at he
      linarith [hz.1])

private theorem linearQuotient_identity {z : ℂ} (hz : 0 < z.re) :
    (z ^ 2 - 1 / 4) * linearQuotient z = linearNumerator z := by
  have hn : z + 1 / 2 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num at he
    linarith
  have he := sub_smul_dslope_of_zero linearNumerator_half z
  rw [smul_eq_mul] at he
  dsimp only [linearQuotient]
  calc
    (z ^ 2 - 1 / 4) * (dslope linearNumerator (1 / 2) z / (z + 1 / 2)) =
        (z - 1 / 2) * dslope linearNumerator (1 / 2) z := by
          rw [show z ^ 2 - 1 / 4 = (z - 1 / 2) * (z + 1 / 2) by ring,
            mul_assoc, mul_div_cancel₀ _ hn]
    _ = _ := he

private theorem linearTail_nonnegative {tau a b : ℝ} (htau : 0 < tau) :
    ∀ᵐ t ∂linearTail tau a b, 0 ≤ t := by
  apply (ae_withDensity_iff (linearDensity_continuous a b).measurable.ennreal_ofReal).2
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht _
  exact htau.le.trans ht

private theorem linearVolume_moment (tau : ℝ) {r : ℝ} (hr : r < 0) :
    Integrable (fun t : ℝ => Real.exp (r * t)) (volume.restrict (Ioi tau)) :=
  integrableOn_exp_mul_Ioi hr tau

private theorem linearVolume_interior (tau : ℝ) {r : ℝ} (hr : r < 0) :
    r ∈ interior (integrableExpSet id (volume.restrict (Ioi tau))) := by
  apply mem_interior.mpr
  exact ⟨Iio 0, fun _ hc => linearVolume_moment tau hc, isOpen_Iio, hr⟩

private theorem linearPolynomial_moment (tau a b : ℝ) {r : ℝ} (hr : r < 0) :
    Integrable (fun t : ℝ => (a * t + b) * Real.exp (r * t))
      (volume.restrict (Ioi tau)) := by
  have h1 : Integrable (fun t : ℝ => t * Real.exp (r * t))
      (volume.restrict (Ioi tau)) := by
    simpa only [pow_one, id_eq] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (linearVolume_interior tau hr) 1
  -- Dominate the absolute polynomial, allowing arbitrary signed coefficients.
  have hmajor := (h1.abs.const_mul |a|).add ((linearVolume_moment tau hr).const_mul |b|)
  refine hmajor.mono' (show AEStronglyMeasurable
    (fun t : ℝ => (a * t + b) * Real.exp (r * t))
    (volume.restrict (Ioi tau)) from
      (show Continuous (fun t : ℝ => (a * t + b) * Real.exp (r * t)) by
        fun_prop).aestronglyMeasurable) ?_
  exact ae_of_all _ fun t => by
    have hp : |a * t + b| ≤ |a| * |t| + |b| := by
      calc
        |a * t + b| ≤ |a * t| + |b| := abs_add_le _ _
        _ = _ := by rw [abs_mul]
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    calc
      |a * t + b| * Real.exp (r * t) ≤
          (|a| * |t| + |b|) * Real.exp (r * t) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
      _ = |a| * |t * Real.exp (r * t)| + |b| * Real.exp (r * t) := by
        rw [abs_mul, Real.abs_exp]
        ring

private theorem linearKernel_bound {t : ℝ} (ht : 0 ≤ t) :
    |linearKernel t| ≤ ((101 / 100 : ℝ) * firstLiMass) * Real.exp (t / 2) := by
  calc
    |linearKernel t| = Real.exp (-t / 2) * |(actualH t).re| := by
      rw [linearKernel, abs_mul, Real.abs_exp]
    _ ≤ Real.exp (-t / 2) * ‖actualH t‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.exp_nonneg _)
    _ ≤ Real.exp (-t / 2) * (((101 / 100 : ℝ) * firstLiMass) * Real.exp t) :=
      mul_le_mul_of_nonneg_left (by simpa only [max_eq_left ht] using actualH_bound t)
        (Real.exp_nonneg _)
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private theorem linearKernel_moment {tau : ℝ} (htau : 0 < tau) {r : ℝ} (hr : r < -(1 / 2 : ℝ)) :
    Integrable (fun t : ℝ => linearKernel t * Real.exp (r * t))
      (volume.restrict (Ioi tau)) := by
  have hi := (linearVolume_moment tau (r := r + 1 / 2) (by linarith)).const_mul
    ((101 / 100 : ℝ) * firstLiMass)
  refine hi.mono' ((linearKernel_continuous.mul
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (r * t)))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  calc
    |linearKernel t| * Real.exp (r * t) ≤
        (((101 / 100 : ℝ) * firstLiMass) * Real.exp (t / 2)) * Real.exp (r * t) :=
      mul_le_mul_of_nonneg_right (linearKernel_bound (htau.le.trans ht.le))
        (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem linearTail_moment {tau a b : ℝ} (htau : 0 < tau)
    (hdeny : ∀ t : ℝ, tau ≤ t → linearKernel t ≤ a * t + b)
    {r : ℝ} (hr : r < -(1 / 2 : ℝ)) :
    Integrable (fun t : ℝ => Real.exp (r * t)) (linearTail tau a b) := by
  unfold linearTail
  -- The closed cutoff has the same restricted volume as the open cutoff.
  rw [← restrict_Ioi_eq_restrict_Ici]
  apply (integrable_withDensity_iff_integrable_smul'
    (linearDensity_continuous a b).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  apply ((linearPolynomial_moment tau a b (by linarith : r < 0)).sub
    (linearKernel_moment htau hr)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  dsimp only [linearDensity, Pi.sub_apply]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hdeny t ht.le)), smul_eq_mul]
  ring

private theorem linearKernel_complex (t : ℝ) :
    (linearKernel t : ℂ) = Complex.exp (-(t : ℂ) / 2) * actualH t := by
  have hi : (actualH t).im = 0 :=
    (actual_complete_H_package.2.choose_spec.2.1 t).2.1
  have he : ((actualH t).re : ℂ) = actualH t := by
    apply Complex.ext <;> simp [hi]
  rw [linearKernel, Complex.ofReal_mul, Complex.ofReal_exp, he]
  congr 2
  push_cast
  ring

private theorem linearKernel_laplace_integrable {z : ℂ} (hz : 1 / 2 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * t) * (linearKernel t : ℂ)) (Ioi 0) := by
  have h := actualH_laplace_integrable (s := z + 1 / 2) (by
    simp only [Complex.add_re]; norm_num; linarith)
  apply h.congr
  exact ae_of_all _ fun t => by
    dsimp only
    rw [linearKernel_complex, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring

private theorem linearKernel_laplace {z : ℂ} (hz : 1 / 2 < z.re) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-z * t) * (linearKernel t : ℂ)) =
      ((firstLiMass : ℂ) * z - deriv shiftedXi z / shiftedXi z) / (z ^ 2 - 1 / 4) := by
  have he : (fun t : ℝ => Complex.exp (-z * t) * (linearKernel t : ℂ)) =
      (fun t : ℝ => Complex.exp (-(z + 1 / 2) * t) * actualH t) := by
    funext t
    rw [linearKernel_complex, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [he, actualH_laplace (by simp only [Complex.add_re]; norm_num; linarith),
    logDeriv_apply, shiftedXi_deriv]
  change _ = ((firstLiMass : ℂ) * z - deriv xiReading (z + 1 / 2) /
    xiReading (z + 1 / 2)) / _
  congr 1 <;> ring

private def linearP (tau a b : ℝ) (z : ℂ) : ℂ := complexMGF id (linearTail tau a b) (-z)
private def linearB (tau a b : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-z * (tau : ℂ)) *
    (((a * tau + b : ℝ) : ℂ) / z + (a : ℂ) / z ^ 2)
private def linearC (tau : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioc 0 tau, Complex.exp (-z * t) * (linearKernel t : ℂ)
private def linearA (tau a b : ℝ) (z : ℂ) : ℂ := linearB tau a b z + linearC tau z
private def linearS (tau a b : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ -z.re ∈ interior (integrableExpSet id (linearTail tau a b))}

private theorem linearPolynomial_laplace_integrable (tau a b : ℝ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => ((a * t + b : ℝ) : ℂ) * Complex.exp (-z * t))
      (Ioi tau) := by
  have h0 := integrable_cexp_mul_of_re_mem_interior_integrableExpSet
    (X := id) (μ := volume.restrict (Ioi tau)) (z := -z)
    ((linearVolume_interior tau) (by simpa using neg_neg_of_pos hz))
  have h1 := integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
    (X := id) (μ := volume.restrict (Ioi tau)) (z := -z)
    ((linearVolume_interior tau) (by simpa using neg_neg_of_pos hz)) 1
  change Integrable _ (volume.restrict (Ioi tau))
  convert (h1.const_mul (a : ℂ)).add (h0.const_mul (b : ℂ)) using 1
  funext t
  simp only [Pi.add_apply, pow_one, id_eq]
  push_cast
  ring

private theorem linearTail_interior {tau a b : ℝ} (htau : 0 < tau)
    (hdeny : ∀ t : ℝ, tau ≤ t → linearKernel t ≤ a * t + b)
    {r : ℝ} (hr : r < -(1 / 2 : ℝ)) :
    r ∈ interior (integrableExpSet id (linearTail tau a b)) := by
  apply mem_interior.mpr
  exact ⟨Iio (-(1 / 2 : ℝ)), fun _ hc => (linearTail_moment htau) hdeny hc, isOpen_Iio, hr⟩

private theorem linearVolume_laplace (tau : ℝ) {z : ℂ} (hz : 0 < z.re) :
    complexMGF id (volume.restrict (Ioi tau)) (-z) =
      Complex.exp (-z * (tau : ℂ)) / z := by
  change (∫ t : ℝ in Ioi tau, Complex.exp (-z * t)) = _
  rw [integral_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hz)]
  simp only [div_neg, neg_div, neg_neg]

private theorem linearVolume_first_moment (tau : ℝ) {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Ioi tau, (t : ℂ) * Complex.exp (-z * t)) =
      Complex.exp (-z * (tau : ℂ)) * ((tau : ℂ) / z + 1 / z ^ 2) := by
  have hz0 : z ≠ 0 := by intro h; subst z; simp at hz
  have hi := hasDerivAt_complexMGF (X := id) (μ := volume.restrict (Ioi tau))
    (z := -z) ((linearVolume_interior tau) (by simpa using neg_neg_of_pos hz))
  have hj : HasDerivAt
      (fun w : ℂ => complexMGF id (volume.restrict (Ioi tau)) (-w))
      (-(∫ t : ℝ in Ioi tau, (t : ℂ) * Complex.exp (-z * t))) z := by
    convert! hi.comp z (hasDerivAt_id z).neg using 1; simp
  have hnear : (fun w : ℂ => complexMGF id (volume.restrict (Ioi tau)) (-w))
      =ᶠ[𝓝 z] (fun w : ℂ => Complex.exp (-w * (tau : ℂ)) / w) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact (linearVolume_laplace tau) hw
  have he := (hj.congr_of_eventuallyEq hnear.symm).unique
    (((hasDerivAt_id z).neg.mul_const (tau : ℂ)).cexp.div (hasDerivAt_id z) hz0)
  apply neg_injective
  rw [he]
  simp only [Pi.neg_apply, id_eq]
  field_simp [hz0]
  ring

private theorem linearPolynomial_laplace (tau a b : ℝ) {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Ioi tau,
      ((a * t + b : ℝ) : ℂ) * Complex.exp (-z * t)) = (linearB tau a b) z := by
  have hi := linearVolume_interior tau (r := -z.re) (by linarith)
  have h0 := integrable_cexp_mul_of_re_mem_interior_integrableExpSet
    (X := id) (μ := volume.restrict (Ioi tau)) (z := -z) (by simpa using hi)
  have h1 := integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
    (X := id) (μ := volume.restrict (Ioi tau)) (z := -z) (by simpa using hi) 1
  have h1' : IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.exp (-z * t)) (Ioi tau) := by
    change Integrable _ (volume.restrict (Ioi tau))
    simpa only [id_eq, pow_one] using h1
  have he : (fun t : ℝ => ((a * t + b : ℝ) : ℂ) * Complex.exp (-z * t)) =
      (fun t : ℝ => (a : ℂ) * ((t : ℂ) * Complex.exp (-z * t)) +
        (b : ℂ) * Complex.exp (-z * t)) := by
    funext t; push_cast; ring
  have h0' : IntegrableOn (fun t : ℝ => Complex.exp (-z * t)) (Ioi tau) := h0
  rw [he, integral_add (h1'.const_mul (a : ℂ)) (h0'.const_mul (b : ℂ)),
    integral_const_mul, integral_const_mul, (linearVolume_first_moment tau) hz]
  change (a : ℂ) * _ + (b : ℂ) * complexMGF id (volume.restrict (Ioi tau)) (-z) = _
  rw [(linearVolume_laplace tau) hz]
  dsimp only [linearB]
  push_cast
  ring

private theorem linearC_differentiable (tau : ℝ) (htau : 0 < tau) : Differentiable ℂ (linearC tau) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t => Complex.exp (-z * t) * (linearKernel t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t =>
    (-(t : ℂ) * Complex.exp (-z * t)) * (linearKernel t : ℂ)
  let bound : ℝ → ℝ := fun t =>
    tau * Real.exp ((‖z₀‖ + 1) * tau) * |linearKernel t|
  have hFc (z : ℂ) : Continuous (F z) := by
    exact (show Continuous (fun t : ℝ => Complex.exp (-z * t)) by fun_prop).mul
      (Complex.continuous_ofReal.comp linearKernel_continuous)
  have hF'c : Continuous (F' z₀) := by
    exact ((show Continuous (fun t : ℝ => -(t : ℂ)) by fun_prop).mul
      (show Continuous (fun t : ℝ => Complex.exp (-z₀ * t)) by fun_prop)).mul
      (Complex.continuous_ofReal.comp linearKernel_continuous)
  have hbound : IntegrableOn bound (Ioc 0 tau) := by
    exact ((linearKernel_continuous.abs.integrableOn_Icc).mono_set Ioc_subset_Icc_self).const_mul _
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc 0 tau)) (F := F) (F' := F')
    (bound := bound) (Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall (fun z => (hFc z).aestronglyMeasurable))
    (((hFc z₀).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    hF'c.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      have hzle : ‖z‖ ≤ ‖z₀‖ + 1 :=
        norm_le_norm_add_const_of_dist_le (le_of_lt (show dist z z₀ < 1 from hz))
      have ht0 : 0 ≤ t := ht.1.le
      have he : ‖Complex.exp (-z * t)‖ ≤ Real.exp ((‖z₀‖ + 1) * tau) := by
        apply (Complex.norm_exp_le_exp_norm _).trans
        apply Real.exp_le_exp.mpr
        calc
          ‖-z * (t : ℂ)‖ = ‖z‖ * t := by simp [Complex.norm_real, abs_of_nonneg ht0]
          _ ≤ (‖z₀‖ + 1) * tau :=
            mul_le_mul hzle ht.2 ht0 (by positivity)
      dsimp only [F', bound]
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ht.2 he (norm_nonneg _) htau.le) (abs_nonneg _)) hbound (by
      exact ae_of_all _ fun t z _ => by
        simpa only [F, F', Pi.neg_apply, id_eq, neg_mul, mul_neg, neg_one_mul,
          one_mul, mul_comm, mul_left_comm, mul_assoc] using
          (((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp.mul_const (linearKernel t : ℂ)))
  exact hd.2.differentiableAt

private theorem linearB_differentiable (tau a b : ℝ) : DifferentiableOn ℂ (linearB tau a b) {z | 0 < z.re} := by
  intro z hz
  have hz0 : z ≠ 0 := by intro h; subst z; simp at hz
  have he : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-w * (tau : ℂ))) z := by
    fun_prop
  exact (he.mul (((differentiableAt_const _).div differentiableAt_id hz0).add
    ((differentiableAt_const _).div (differentiableAt_id.pow 2)
      (pow_ne_zero _ hz0)))).differentiableWithinAt

private theorem linearA_differentiable (tau a b : ℝ) (htau : 0 < tau) : DifferentiableOn ℂ (linearA tau a b) {z | 0 < z.re} :=
  (linearB_differentiable tau a b).add (linearC_differentiable tau htau).differentiableOn

private theorem linearTail_laplace {tau a b : ℝ} (htau : 0 < tau)
    (hdeny : ∀ t : ℝ, tau ≤ t → linearKernel t ≤ a * t + b)
    {z : ℂ} (hz : 1 / 2 < z.re) :
    (linearP tau a b) z = (linearA tau a b) z - linearNumerator z / (z ^ 2 - 1 / 4) := by
  have hzpos : 0 < z.re := by linarith
  have hk := linearKernel_laplace_integrable hz
  have hkt : IntegrableOn (fun t : ℝ => Complex.exp (-z * t) * (linearKernel t : ℂ))
      (Ioi tau) := hk.mono_set (Ioi_subset_Ioi htau.le)
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hk.mono_set Ioc_subset_Ioi_self) hkt
  rw [Ioc_union_Ioi_eq_Ioi htau.le, linearKernel_laplace hz] at hsplit
  have hp : (linearP tau a b) z = (linearB tau a b) z -
      ∫ t : ℝ in Ioi tau, Complex.exp (-z * t) * (linearKernel t : ℂ) := by
    change (∫ t : ℝ, Complex.exp (-z * t)
      ∂(volume.restrict (Ici tau)).withDensity
        (fun t => ENNReal.ofReal ((linearDensity a b) t))) = _
    rw [← restrict_Ioi_eq_restrict_Ici]
    rw [integral_withDensity_eq_integral_toReal_smul
      (linearDensity_continuous a b).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have he : (fun t : ℝ => (ENNReal.ofReal ((linearDensity a b) t)).toReal •
        Complex.exp (-z * t)) =ᵐ[volume.restrict (Ioi tau)]
        (fun t : ℝ => ((a * t + b : ℝ) : ℂ) * Complex.exp (-z * t) -
          Complex.exp (-z * t) * (linearKernel t : ℂ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [linearDensity]
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hdeny t ht.le)), Complex.real_smul]
      push_cast
      ring
    rw [integral_congr_ae he, integral_sub ((linearPolynomial_laplace_integrable tau a b) hzpos) hkt,
      (linearPolynomial_laplace tau a b) hzpos]
  rw [hp]
  dsimp only [linearA, linearC, linearNumerator]
  linear_combination hsplit

private theorem linearS_open (tau a b : ℝ) : IsOpen (linearS tau a b) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_interior.preimage Complex.continuous_re.neg)

private theorem linearS_convex (tau a b : ℝ) : Convex ℝ (linearS tau a b) :=
  (convex_halfSpace_re_gt 0).inter
    ((convex_integrableExpSet (X := id) (μ := (linearTail tau a b))).interior.linear_preimage
      (-Complex.reCLM.toLinearMap))

private theorem linearS_initial {tau a b : ℝ} (htau : 0 < tau)
    (hdeny : ∀ t : ℝ, tau ≤ t → linearKernel t ≤ a * t + b)
    {z : ℂ} (hz : 1 / 2 < z.re) : z ∈ (linearS tau a b) :=
  ⟨by linarith, (linearTail_interior htau) hdeny (by linarith)⟩

private theorem linearP_analytic (tau a b : ℝ) : AnalyticOnNhd ℂ (linearP tau a b) (linearS tau a b) := by
  intro z hz
  exact (analyticAt_complexMGF (X := id) (μ := (linearTail tau a b)) (z := -z)
    (by simpa using hz.2)).comp (analyticAt_id.neg)

private theorem linearD_ne {z : ℂ} (hz : 0 < z.re) (hc : z ≠ 1 / 2) :
    z ^ 2 - 1 / 4 ≠ 0 := by
  rw [show z ^ 2 - 1 / 4 = (z - 1 / 2) * (z + 1 / 2) by ring]
  refine mul_ne_zero (sub_ne_zero.mpr hc) ?_
  intro h
  have he := congrArg Complex.re h
  norm_num at he
  linarith

private theorem linear_cross_identity {tau a b : ℝ} (htau : 0 < tau)
    (hdeny : ∀ t : ℝ, tau ≤ t → linearKernel t ≤ a * t + b)
    {z : ℂ} (hz : z ∈ (linearS tau a b)) :
    (z ^ 2 - 1 / 4) * shiftedXi z * (linearP tau a b) z =
      ((z ^ 2 - 1 / 4) * (linearA tau a b) z - (firstLiMass : ℂ) * z) * shiftedXi z +
        deriv shiftedXi z := by
  let D : ℂ → ℂ := fun z => z ^ 2 - 1 / 4
  let f : ℂ → ℂ := fun z => D z * shiftedXi z * (linearP tau a b) z
  let g : ℂ → ℂ := fun z =>
    (D z * (linearA tau a b) z - (firstLiMass : ℂ) * z) * shiftedXi z + deriv shiftedXi z
  have hD : Differentiable ℂ D := by fun_prop
  have hA := (linearA_differentiable tau a b htau).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)
  have hf : AnalyticOnNhd ℂ f (linearS tau a b) := fun z hz =>
    ((hD.analyticAt z).mul (shiftedXi_differentiable.analyticAt z)).mul ((linearP_analytic tau a b) z hz)
  have hg : AnalyticOnNhd ℂ g (linearS tau a b) := fun z hz =>
    ((((hD.analyticAt z).mul (hA z hz.1)).sub (analyticAt_const.mul analyticAt_id)).mul
      (shiftedXi_differentiable.analyticAt z)).add (shiftedXi_differentiable.analyticAt z).deriv
  have hnear : f =ᶠ[𝓝 (1 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 / 2 : ℝ) < (1 : ℂ).re by norm_num)] with w hw
    have hwpos : 0 < w.re := by linarith
    have hwc : w ≠ 1 / 2 := by intro h; rw [h] at hw; norm_num at hw
    have hD0 := linearD_ne hwpos hwc
    have hX0 : shiftedXi w ≠ 0 := xiReading_ne_zero_right (by
      change 1 < (w + 1 / 2).re
      norm_num
      linarith)
    dsimp only [f, g, D]
    calc
      (w ^ 2 - 1 / 4) * shiftedXi w * (linearP tau a b) w =
          shiftedXi w * ((w ^ 2 - 1 / 4) * (linearP tau a b) w) := by ring
      _ = shiftedXi w * ((w ^ 2 - 1 / 4) * (linearA tau a b) w - linearNumerator w) := by
        rw [(linearTail_laplace htau) hdeny hw, mul_sub, mul_div_cancel₀ _ hD0]
      _ = _ := by
        dsimp only [linearNumerator]
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hX0]
        ring
  exact analytic_continuation_unique hf hg (linearS_convex tau a b).isPreconnected
    (linearS_initial htau hdeny (z := 1) (by norm_num)) hnear hz

private theorem linear_germ {tau a b : ℝ} (htau : 0 < tau)
    (hdeny : ∀ t : ℝ, tau ≤ t → linearKernel t ≤ a * t + b)
    {z : ℂ} (hz : z ∈ (linearS tau a b) ∩ linearU) :
    (linearP tau a b) =ᶠ[𝓝 z] (fun w => (linearA tau a b) w - linearQuotient w) := by
  have hU : IsOpen ((linearS tau a b) ∩ linearU) := (linearS_open tau a b).inter linearU_open
  have hA := (linearA_differentiable tau a b htau).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)
  have hQ := linearQuotient_differentiable.analyticOnNhd linearU_open
  have heq : ∀ w ∈ (linearS tau a b) ∩ linearU, w ≠ 1 / 2 →
      (linearP tau a b) w = (linearA tau a b) w - linearQuotient w := by
    intro w hw hwc
    have hc := (linear_cross_identity htau) hdeny hw.1
    have hq := linearQuotient_identity hw.1.1
    have hD0 := linearD_ne hw.1.1 hwc
    have hX0 := hw.2.2
    have hn : (linearNumerator w) * shiftedXi w =
        (firstLiMass : ℂ) * w * shiftedXi w - deriv shiftedXi w := by
      dsimp only [linearNumerator]
      rw [sub_mul, div_mul_cancel₀ _ hX0]
    apply mul_left_cancel₀ hD0
    apply mul_left_cancel₀ hX0
    rw [mul_sub, mul_sub]
    calc
      shiftedXi w * ((w ^ 2 - 1 / 4) * (linearP tau a b) w) =
          ((w ^ 2 - 1 / 4) * (linearA tau a b) w - (firstLiMass : ℂ) * w) * shiftedXi w +
            deriv shiftedXi w := by linear_combination hc
      _ = shiftedXi w * ((w ^ 2 - 1 / 4) * (linearA tau a b) w) -
          shiftedXi w * ((w ^ 2 - 1 / 4) * linearQuotient w) := by
        rw [hq]
        linear_combination hn
  have hevery : ∀ w ∈ (linearS tau a b) ∩ linearU, (linearP tau a b) w = (linearA tau a b) w - linearQuotient w := by
    intro w hw
    by_cases hwc : w = 1 / 2
    · subst w
      have hloc : (linearP tau a b) =ᶠ[𝓝 (1 / 2 : ℂ)] (fun v => (linearA tau a b) v - linearQuotient v) := by
        apply (((linearP_analytic tau a b) _ hw.1).frequently_eq_iff_eventually_eq
          ((hA _ hw.1.1).sub (hQ _ hw.2))).mp
        apply Filter.Eventually.frequently
        have hdom : ∀ᶠ v in 𝓝 (1 / 2 : ℂ), v ∈ (linearS tau a b) ∩ linearU := hU.mem_nhds hw
        filter_upwards [hdom.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with v hv hvc
        exact heq v hv hvc
      exact hloc.eq_of_nhds
    · exact heq w hw hwc
  filter_upwards [hU.mem_nhds hz] with w hw
  exact hevery w hw

private theorem linear_tail_denial_implies_rh (tau a b : ℝ) (htau : 0 < tau)
    (hdeny : ∀ t : ℝ, tau ≤ t → linearKernel t ≤ a * t + b) :
    RiemannHypothesis := by
  let Uminus : Set ℂ := {w | -w ∈ linearU}
  let E : ℂ → ℂ := fun w => (linearA tau a b) (-w) - linearQuotient (-w)
  have hopen : IsOpen Uminus := linearU_open.preimage continuous_neg
  have hreal (t : ℝ) (ht : t < 0) : (t : ℂ) ∈ Uminus := by
    change -(t : ℂ) ∈ linearU
    have h := linearU_real (-t) (by linarith)
    simpa only [Complex.ofReal_neg] using h
  have hE : DifferentiableOn ℂ E Uminus := by
    intro w hw
    have ha := (linearA_differentiable tau a b htau).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw.1)
    have hq := linearQuotient_differentiable.differentiableAt (linearU_open.mem_nhds hw)
    exact ((ha.sub hq).comp w differentiableAt_id.neg).differentiableWithinAt
  have hm : ∀ t : ℝ, t < 0 → Integrable (fun x : ℝ => Real.exp (t * x)) (linearTail tau a b) := by
    apply D5.S3.Analytic.Laplace.NonnegativeBoundary.integrable_exp_on_real_ray
      (linearTail_nonnegative htau) hopen hreal hE
      (show (integrableExpSet id (linearTail tau a b)).Nonempty from
        ⟨-1, (linearTail_moment htau) hdeny (by norm_num)⟩)
    intro t ht hti
    have hsu : -(t : ℂ) ∈ (linearS tau a b) ∩ linearU := by
      refine ⟨⟨?_, ?_⟩, hreal t ht⟩
      · simp only [Complex.neg_re, Complex.ofReal_re]; linarith
      · simpa only [Complex.neg_re, Complex.ofReal_re, neg_neg] using hti
    have heq := ((linear_germ htau) hdeny hsu).comp_tendsto
      ((continuous_neg : Continuous (fun w : ℂ => -w)).tendsto (t : ℂ))
    filter_upwards [heq] with w hw
    dsimp only [Function.comp_def, linearP] at hw
    simpa only [E, neg_neg] using hw.symm
  have hsall {z : ℂ} (hz : 0 < z.re) : z ∈ (linearS tau a b) := by
    refine ⟨hz, mem_interior.mpr ?_⟩
    exact ⟨Iio 0, fun t ht => hm t ht, isOpen_Iio,
      show -z.re < 0 from neg_neg_of_pos hz⟩
  let G : ℂ → ℂ := fun z =>
    (z ^ 2 - 1 / 4) * ((linearP tau a b) z - (linearA tau a b) z) + (firstLiMass : ℂ) * z
  have hP : AnalyticOnNhd ℂ (linearP tau a b) {z | 0 < z.re} := fun z hz =>
    (linearP_analytic tau a b) z (hsall hz)
  have hA := (linearA_differentiable tau a b htau).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)
  have hG : AnalyticOnNhd ℂ G {z | 0 < z.re} := by
    intro z hz
    exact (((analyticAt_id.pow 2).sub analyticAt_const).mul
      ((hP z hz).sub (hA z hz))).add (analyticAt_const.mul analyticAt_id)
  have hode : ∀ z ∈ {z : ℂ | 0 < z.re}, deriv shiftedXi z = G z * shiftedXi z := by
    intro z hz
    have hc := (linear_cross_identity htau) hdeny (hsall hz)
    dsimp only [G]
    linear_combination -hc
  have hfree := D5.S3.Weil.Probability.AnalyticLogarithmicContinuation.analytic_linear_ode_zero_free
    (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt 0).isPreconnected
    (fun z _ => shiftedXi_differentiable.analyticAt z) hG
    (p := (1 / 2 : ℂ)) (by norm_num)
    (by rw [shiftedXi_half]; norm_num) hode
  apply D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction.golden_right_half_strip_implies_rh
  intro rho hzero hright hone
  have hw : 0 < (rho - (1 / 2 : ℂ)).re := by
    simp only [Complex.sub_re]; norm_num; linarith
  have hx : xiReading rho = 0 := (xiReading_eq_zero_iff_nontrivial rho).mpr
    ⟨hzero, by linarith, hone⟩
  exact hfree (rho - 1 / 2) hw (by
    simpa only [shiftedXi, sub_add_cancel] using hx)

/-- An affine upper bound on any positive tail of the full literal arithmetic
kernel forces RH. The slope and intercept may have either sign. -/
theorem actual_kernel_affine_tail_implies_rh (tau a b : ℝ) (htau : 0 < tau)
    (hdeny : ∀ t : ℝ, tau ≤ t → ActualKernelLocalPositivity.K t ≤ a * t + b) :
    RiemannHypothesis := by
  apply linear_tail_denial_implies_rh tau a b htau
  intro t ht
  rw [linearKernel_arithmetic (htau.trans_le ht)]
  simpa only [ActualKernelLocalPositivity.K, abs_of_pos (htau.trans_le ht)] using hdeny t ht

#print axioms actual_kernel_affine_tail_implies_rh

/-- The contrapositive of the affine-tail criterion gives an excess over the linear
majorant at a logarithmic argument at least `log 10000`. -/
theorem actual_linear_peak_of_not_rh (hnot : ¬ RiemannHypothesis) :
    ∃ y : ℝ, Real.log 10000 ≤ y ∧ 4 * y + 9 <
      Real.exp (-y / 2) * (D5.S3.Arith.Robin.CompleteMertensPeak.U (Real.exp y) -
        Real.log (2 * Real.pi) + trivialT y) := by
  by_contra hnone
  push Not at hnone
  apply hnot
  apply actual_kernel_affine_tail_implies_rh linearCutoff 4 9 linearCutoff_pos
  intro t ht
  simpa only [ActualKernelLocalPositivity.K, abs_of_pos (linearCutoff_pos.trans_le ht)] using
    hnone t ht

#print axioms actual_linear_peak_of_not_rh

namespace ActualKernelSubexponential

open ActualKernelLocalPositivity

private def L (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, Complex.exp (-z * t) * (K t : ℂ)

/-- On the positive axis the arithmetic kernel equals the normalized real zero series. -/
theorem K_eq_linearKernel {t : ℝ} (ht : 0 < t) :
    K t = Real.exp (-t / 2) * (actualH t).re := by
  change K t = linearKernel t
  rw [linearKernel_arithmetic ht]
  simp only [K, abs_of_pos ht]

private theorem K_complex {t : ℝ} (ht : 0 < t) :
    (K t : ℂ) = Complex.exp (-(t : ℂ) / 2) * actualH t := by
  rw [K_eq_linearKernel ht]
  exact linearKernel_complex t

private theorem exponential_moment {b : ℝ} (hb : b < 0) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (b * t)) (Ioi 0) := by
  have hi : b ∈ interior (integrableExpSet id (volume.restrict (Ioi (0 : ℝ)))) := by
    apply mem_interior.mpr
    exact ⟨Iio 0, fun c hc => integrableOn_exp_mul_Ioi hc 0, isOpen_Iio, hb⟩
  change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
  simpa only [id_eq] using
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet hi n

private theorem integrand_continuous (z : ℂ) :
    Continuous (fun t : ℝ => Complex.exp (-z * t) * (K t : ℂ)) := by
  exact (show Continuous (fun t : ℝ => Complex.exp (-z * t)) by fun_prop).mul
    (Complex.continuous_ofReal.comp K_continuous)

private theorem integrand_norm (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-z * t) * (K t : ℂ)‖ = Real.exp (-z.re * t) * |K t| := by
  simp [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]

private theorem laplace_integrable
    (hsub : ∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, |K t| ≤ C * Real.exp (β * |t|))
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * t) * (K t : ℂ)) (Ioi 0) := by
  by_cases hright : 1 / 2 < z.re
  · apply (linearKernel_laplace_integrable hright).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [K_eq_linearKernel ht]
    rfl
  · obtain ⟨C, _, hC⟩ := hsub (z.re / 2) (by linarith)
    have hmajor : IntegrableOn
        (fun t : ℝ => C * Real.exp ((-(z.re / 2)) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(z.re / 2) < 0) 0).const_mul C
    refine hmajor.mono' (integrand_continuous z).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [integrand_norm]
    calc
      Real.exp (-z.re * t) * |K t| ≤
          Real.exp (-z.re * t) * (C * Real.exp ((z.re / 2) * t)) :=
        mul_le_mul_of_nonneg_left (by simpa only [abs_of_pos (show 0 < t from ht)] using hC t)
          (Real.exp_nonneg _)
      _ = C * Real.exp ((-(z.re / 2)) * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

private theorem laplace_analytic
    (hsub : ∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, |K t| ≤ C * Real.exp (β * |t|)) :
    AnalyticOnNhd ℂ L {z | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ L {z | 0 < z.re} := by
    intro z₀ hz₀
    change 0 < z₀.re at hz₀
    let F : ℂ → ℝ → ℂ := fun z t => Complex.exp (-z * t) * (K t : ℂ)
    let F' : ℂ → ℝ → ℂ := fun z t =>
      (-(t : ℂ) * Complex.exp (-z * t)) * (K t : ℂ)
    obtain ⟨C, _, hC⟩ := hsub (z₀.re / 4) (by linarith)
    let bound : ℝ → ℝ := fun t => C * (t * Real.exp ((-(z₀.re / 4)) * t))
    have hb : IntegrableOn bound (Ioi 0) := by
      change Integrable bound (volume.restrict (Ioi (0 : ℝ)))
      simpa only [bound, pow_one, IntegrableOn] using
        (exponential_moment (by linarith : -(z₀.re / 4) < 0) 1).const_mul C
    have hF'c : Continuous (F' z₀) := by
      exact ((show Continuous (fun t : ℝ => -(t : ℂ)) by fun_prop).mul
        (show Continuous (fun t : ℝ => Complex.exp (-z₀ * t)) by fun_prop)).mul
        (Complex.continuous_ofReal.comp K_continuous)
    have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ∀ z ∈ {w : ℂ | z₀.re / 2 < w.re}, ‖F' z t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht0 : 0 ≤ t := ht.le
      have hexp : Real.exp (-z.re * t) ≤ Real.exp (-(z₀.re / 2) * t) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (by linarith) ht0
      have hk : |K t| ≤ C * Real.exp ((z₀.re / 4) * t) := by
        simpa only [abs_of_pos (show 0 < t from ht)] using hC t
      dsimp only [F', bound]
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht0, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      calc
        t * Real.exp (-z.re * t) * |K t| ≤
            t * Real.exp (-(z₀.re / 2) * t) * (C * Real.exp ((z₀.re / 4) * t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp ht0) hk
            (abs_nonneg _) (mul_nonneg ht0 (Real.exp_nonneg _))
        _ = C * (t * Real.exp ((-(z₀.re / 4)) * t)) := by
          calc
            _ = C * t * (Real.exp (-(z₀.re / 2) * t) *
                Real.exp ((z₀.re / 4) * t)) := by ring
            _ = C * t * Real.exp (-(z₀.re / 4) * t) := by
              rw [← Real.exp_add,
                show -(z₀.re / 2) * t + (z₀.re / 4) * t = -(z₀.re / 4) * t by ring]
            _ = _ := by ring
    have hdiff : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ∀ z ∈ {w : ℂ | z₀.re / 2 < w.re}, HasDerivAt (F · t) (F' z t) z := by
      exact ae_of_all _ fun t z _ => by
        simpa only [F, F', Pi.neg_apply, id_eq, neg_mul, mul_neg, neg_one_mul,
          one_mul, mul_comm, mul_left_comm, mul_assoc] using
          (((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp.mul_const (K t : ℂ))
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := F') (bound := bound)
      (s := {z : ℂ | z₀.re / 2 < z.re})
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
        change z₀.re / 2 < z₀.re
        linarith))
      (Eventually.of_forall fun z => (integrand_continuous z).aestronglyMeasurable)
      (laplace_integrable hsub hz₀) hF'c.aestronglyMeasurable hbound hb hdiff
    exact hderiv.2.differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd hopen

private theorem laplace_initial {z : ℂ} (hz : 1 / 2 < z.re) :
    L z = ((firstLiMass : ℂ) * z - deriv shiftedXi z / shiftedXi z) /
      (z ^ 2 - 1 / 4) := by
  rw [← linearKernel_laplace hz]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [K_complex ht, linearKernel_complex]

private theorem cross_initial {z : ℂ} (hz : 1 / 2 < z.re) :
    (z ^ 2 - 1 / 4) * shiftedXi z * L z =
      (firstLiMass : ℂ) * z * shiftedXi z - deriv shiftedXi z := by
  have hD : z ^ 2 - 1 / 4 ≠ 0 := by
    rw [show z ^ 2 - 1 / 4 = (z - 1 / 2) * (z + 1 / 2) by ring]
    apply mul_ne_zero
    · intro h
      have he := congrArg Complex.re h
      norm_num at he
      linarith
    · intro h
      have he := congrArg Complex.re h
      norm_num at he
      linarith
  have hX : shiftedXi z ≠ 0 := xiReading_ne_zero_right (by
    change 1 < (z + 1 / 2).re
    norm_num
    linarith)
  calc
    (z ^ 2 - 1 / 4) * shiftedXi z * L z =
        shiftedXi z * ((z ^ 2 - 1 / 4) * L z) := by ring
    _ = shiftedXi z * ((firstLiMass : ℂ) * z - deriv shiftedXi z / shiftedXi z) := by
      rw [laplace_initial hz, mul_div_cancel₀ _ hD]
    _ = _ := by
      rw [mul_sub, mul_div_cancel₀ _ hX]
      ring

private theorem cross_identity
    (hsub : ∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, |K t| ≤ C * Real.exp (β * |t|))
    {z : ℂ} (hz : 0 < z.re) :
    (z ^ 2 - 1 / 4) * shiftedXi z * L z =
      (firstLiMass : ℂ) * z * shiftedXi z - deriv shiftedXi z := by
  let f : ℂ → ℂ := fun w => (w ^ 2 - 1 / 4) * shiftedXi w * L w
  let g : ℂ → ℂ := fun w =>
    (firstLiMass : ℂ) * w * shiftedXi w - deriv shiftedXi w
  have hf : AnalyticOnNhd ℂ f {w | 0 < w.re} := fun w hw =>
    (((analyticAt_id.pow 2).sub analyticAt_const).mul
      (shiftedXi_differentiable.analyticAt w)).mul (laplace_analytic hsub w hw)
  have hg : AnalyticOnNhd ℂ g {w | 0 < w.re} := fun w _ =>
    ((analyticAt_const.mul analyticAt_id).mul
      (shiftedXi_differentiable.analyticAt w)).sub
      (shiftedXi_differentiable.analyticAt w).deriv
  have hnear : f =ᶠ[𝓝 (1 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 / 2 : ℝ) < (1 : ℂ).re by norm_num)] with w hw
    exact cross_initial hw
  exact analytic_continuation_unique hf hg (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ {w : ℂ | 0 < w.re} by norm_num) hnear hz

/-- Every positive exponential rate bounds the full literal arithmetic K,
with a rate-dependent positive constant and all real arguments. This is
definitionally the original implication to Mathlib's RiemannHypothesis.
The single local data operator supplies both the growth operand and the
zeta-zero operand of that exact definition; neither component is an anchor. -/
theorem actual_kernel_subexponential_implies_rh :
    let data : (ℝ × ℂ) → (ℝ × ℂ) :=
      fun p => (ActualKernelLocalPositivity.K p.1, riemannZeta p.2)
    (∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, |(data (t, 0)).1| ≤ C * Real.exp (β * |t|)) →
      ∀ (rho : ℂ) (_ : (data (0, rho)).2 = 0)
        (_ : ¬∃ n : ℕ, rho = -2 * (n + 1)) (_ : rho ≠ 1), rho.re = 1 / 2 := by
  change (∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, |ActualKernelLocalPositivity.K t| ≤ C * Real.exp (β * |t|)) →
      RiemannHypothesis
  intro hsub
  let G : ℂ → ℂ := fun z => (firstLiMass : ℂ) * z - (z ^ 2 - 1 / 4) * L z
  have hG : AnalyticOnNhd ℂ G {z | 0 < z.re} := by
    intro z hz
    exact (analyticAt_const.mul analyticAt_id).sub
      (((analyticAt_id.pow 2).sub analyticAt_const).mul (laplace_analytic hsub z hz))
  have hode : ∀ z ∈ {z : ℂ | 0 < z.re}, deriv shiftedXi z = G z * shiftedXi z := by
    intro z hz
    have hc := cross_identity hsub hz
    dsimp only [G]
    linear_combination hc
  have hfree :=
    D5.S3.Weil.Probability.AnalyticLogarithmicContinuation.analytic_linear_ode_zero_free
      (isOpen_lt continuous_const Complex.continuous_re)
      (convex_halfSpace_re_gt 0).isPreconnected
      (fun z _ => shiftedXi_differentiable.analyticAt z) hG
      (p := (1 / 2 : ℂ)) (by norm_num)
      (by rw [shiftedXi_half]; norm_num) hode
  apply D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction.golden_right_half_strip_implies_rh
  intro rho hzero hright hone
  have hw : 0 < (rho - (1 / 2 : ℂ)).re := by
    simp only [Complex.sub_re]
    norm_num
    linarith
  have hx : xiReading rho = 0 := (xiReading_eq_zero_iff_nontrivial rho).mpr
    ⟨hzero, by linarith, hone⟩
  exact hfree (rho - 1 / 2) hw (by
    simpa only [shiftedXi, sub_add_cancel] using hx)

end ActualKernelSubexponential

end D5.S3.Weil.Mertens.IntegratedExplicit
end
