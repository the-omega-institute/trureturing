/- GID: D5/S3/Analytic/Fourier/CauchyCornerTrace
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace norm of a rectangular Cauchy corner via rotated Laplace factors. -/

import D5.S3.Quantum.Analysis.Wigner.IntegralKernelGram
import D5.S3.Quantum.Analysis.TraceClass.IdealNorm
import D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Rectangular Cauchy corners on the line -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity HilbertSchmidt
open scoped ENNReal ComplexConjugate
open D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem

namespace D5.S3.Analytic.Fourier.CauchyCornerTrace

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)
local notation "ρ" => ((Real.sqrt 2)⁻¹)

private def rotation : ℂ := ⟨ρ, ρ⟩

private theorem rotation_re : rotation.re = ρ := rfl

private theorem rotation_norm : ‖rotation‖ = 1 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hρ : ρ ^ 2 = 1 / 2 := by rw [inv_pow, hs]; norm_num
  have hre : rotation.im = ρ := rfl
  have hsq : ‖rotation‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, rotation_re, hre, ← sq]
    linarith only [hρ]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa using hsq)

private def rate (a x : ℝ) : ℂ :=
  (a : ℂ) / 2 * rotation + conj rotation * (x : ℂ)

private theorem rate_re (a x : ℝ) : (rate a x).re = ρ * (a / 2 + x) := by
  simp [rate, Complex.mul_re, rotation_re]
  ring

private def denom (a x y : ℝ) : ℂ := (a : ℂ) - Complex.I * (↑x + ↑y)

private theorem denom_re (a x y : ℝ) : (denom a x y).re = a := by
  simp [denom, Complex.sub_re, Complex.mul_re, Complex.add_im]

private theorem rate_add (a x y : ℝ) : rate a x + rate a y = rotation * denom a x y := by
  have hc : conj rotation = -(rotation * Complex.I) := by
    apply Complex.ext <;> simp [rotation, Complex.mul_re, Complex.mul_im]
  rw [rate, rate, hc, denom]
  ring

/-- The resolvent kernel in distances from the cut, extended by zero off the rectangle. -/
def cornerKernel (a L R : ℝ) : ℝ × ℝ → ℂ :=
  (Ioo 0 L ×ˢ Ioo 0 R).indicator fun p => (denom a p.1 p.2)⁻¹

private def feature (c : ℂ) (a L : ℝ) : ℝ × ℝ → ℂ :=
  (Ioi 0 ×ˢ Ioo 0 L).indicator fun p => c * Complex.exp (-(rate a p.2) * (p.1 : ℂ))

private theorem feature_measurable (c : ℂ) (a L : ℝ) : Measurable (feature c a L) := by
  apply Measurable.indicator _ (measurableSet_Ioi.prod measurableSet_Ioo)
  unfold rate
  fun_prop

private theorem feature_sq (c : ℂ) (hc : ‖c‖ = 1) (a L : ℝ) (p : ℝ × ℝ) :
    ‖feature c a L p‖ ^ 2 =
      (Ioi 0 ×ˢ Ioo 0 L).indicator (fun p : ℝ × ℝ =>
        Real.exp (-(ρ * (a + 2 * p.2)) * p.1)) p := by
  by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 L
  · simp only [feature, indicator_of_mem hp, norm_mul, hc, one_mul, Complex.norm_exp,
      ← Real.exp_nat_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.neg_re, rate_re]
    norm_cast
    congr 1
    ring
  · simp [feature, indicator_of_notMem hp]

private theorem feature_section (a L x : ℝ) (ha : 0 < a) :
    Integrable (fun t : ℝ => (Ioi 0 ×ˢ Ioo 0 L).indicator
      (fun p : ℝ × ℝ => Real.exp (-(ρ * (a + 2 * p.2)) * p.1)) (t, x)) vol ∧
    (∫ t : ℝ, (Ioi 0 ×ˢ Ioo 0 L).indicator
      (fun p : ℝ × ℝ => Real.exp (-(ρ * (a + 2 * p.2)) * p.1)) (t, x)) =
      (Ioo 0 L).indicator (fun x => (ρ * (a + 2 * x))⁻¹) x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) L
  · have hρ : 0 < ρ := by positivity
    have hn : -(ρ * (a + 2 * x)) < 0 :=
      neg_lt_zero.mpr (mul_pos hρ (by linarith [hx.1]))
    have he (t : ℝ) :
        (Ioi 0 ×ˢ Ioo 0 L).indicator (fun p : ℝ × ℝ =>
          Real.exp (-(ρ * (a + 2 * p.2)) * p.1)) (t, x) =
        (Ioi 0).indicator (fun t => Real.exp (-(ρ * (a + 2 * x)) * t)) t := by
      by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht, hx]
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioi, indicator_of_mem hx]
    exact ⟨(integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_exp_mul_Ioi hn 0),
      by rw [integral_exp_mul_Ioi hn]; simp [div_eq_mul_inv]⟩
  · simp [hx]

private theorem feature_integrable (c : ℂ) (hc : ‖c‖ = 1) {a L : ℝ}
    (ha : 0 < a) :
    Integrable (fun p => ‖feature c a L p‖ ^ 2) volPair := by
  have hm : AEStronglyMeasurable (fun p => ‖feature c a L p‖ ^ 2) volPair :=
    ((feature_measurable c a L).norm.pow_const 2).aestronglyMeasurable
  refine (integrable_prod_iff' hm).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
  · simpa only [feature_sq c hc] using (feature_section a L x ha).1
  · simp_rw [Real.norm_of_nonneg (sq_nonneg _), feature_sq c hc,
      (feature_section a L _ ha).2]
    apply (integrable_indicator_iff measurableSet_Ioo).2
    have hcont : ContinuousOn (fun x : ℝ => (ρ * (a + 2 * x))⁻¹) (Icc 0 L) := by
      refine (by fun_prop : Continuous (fun x : ℝ => ρ * (a + 2 * x))).continuousOn.inv₀ ?_
      intro x hx
      exact mul_ne_zero (by positivity) (by linarith [hx.1])
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem feature_memLp (c : ℂ) (hc : ‖c‖ = 1) {a L : ℝ} (ha : 0 < a) :
    MemLp (feature c a L) 2 volPair :=
  (memLp_two_iff_integrable_sq_norm (feature_measurable c a L).aestronglyMeasurable).2
    (feature_integrable c hc ha)

private theorem feature_energy (c : ℂ) (hc : ‖c‖ = 1) {a L : ℝ} (ha : 0 < a)
    (hL : 0 ≤ L) :
    (∫ p, ‖feature c a L p‖ ^ 2 ∂volPair) = ρ * Real.log (1 + 2 * L / a) := by
  rw [integral_prod_symm _ (feature_integrable c hc ha)]
  simp_rw [feature_sq c hc, (feature_section a L _ ha).2]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL]
  simp_rw [mul_inv]
  rw [intervalIntegral.integral_const_mul]
  simp_rw [add_comm a]
  rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ => x⁻¹) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [add_comm (2 * L) a]
  simp only [mul_zero, zero_add, smul_eq_mul, inv_inv]
  rw [integral_inv_of_pos ha (by linarith)]
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hρ : Real.sqrt 2 * (2 : ℝ)⁻¹ = ρ := by
    field_simp
    nlinarith only [hs]
  rw [← mul_assoc, hρ]
  congr 2
  field_simp

private theorem corner_memLp {a L R : ℝ} (ha : 0 < a) :
    MemLp (cornerKernel a L R) 2 volPair := by
  have hs : MeasurableSet (Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) R) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hmeas : Measurable (cornerKernel a L R) := by
    apply Measurable.indicator _ hs
    unfold denom
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  have hb : Integrable ((Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) R).indicator
      (fun _ => a⁻¹ ^ 2)) volPair := by
    apply (integrable_indicator_iff hs).2
    apply integrableOn_const
    · rw [Measure.prod_prod]
      simp [Real.volume_Ioo, ENNReal.mul_ne_top]
    · exact enorm_ne_top
  refine hb.mono' ((hmeas.norm.pow_const 2).aestronglyMeasurable) (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hp : p ∈ Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) R
  · simp only [cornerKernel, indicator_of_mem hp, norm_inv]
    apply pow_le_pow_left₀ (by positivity) _ 2
    have hn : a ≤ ‖denom a p.1 p.2‖ := by
      simpa [denom_re] using Complex.re_le_norm (denom a p.1 p.2)
    exact inv_anti₀ ha hn
  · simp [cornerKernel, indicator_of_notMem hp]

private theorem corner_feature (a L R : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    cornerKernel a L R p =
      ∫ t, feature 1 a L (t, p.1) * feature rotation a R (t, p.2) := by
  by_cases hx : p.1 ∈ Ioo (0 : ℝ) L
  · by_cases hy : p.2 ∈ Ioo (0 : ℝ) R
    · rw [cornerKernel, indicator_of_mem (show p ∈ Ioo 0 L ×ˢ Ioo 0 R from ⟨hx, hy⟩)]
      have hi (t : ℝ) :
          feature 1 a L (t, p.1) * feature rotation a R (t, p.2) =
          (Ioi 0).indicator (fun t : ℝ =>
            rotation * Complex.exp (-(rate a p.1 + rate a p.2) * (t : ℂ))) t := by
        by_cases ht : t ∈ Ioi (0 : ℝ)
        · simp only [feature, indicator_apply, mem_prod, ht, hx, hy, and_self, ite_true,
            one_mul]
          rw [mul_left_comm, ← Complex.exp_add]
          congr 2
          ring
        · simp [feature, ht]
      simp_rw [hi]
      rw [integral_indicator measurableSet_Ioi, integral_const_mul,
        integral_exp_mul_complex_Ioi]
      · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
        rw [rate_add]
        have hrot : rotation ≠ 0 := by
          intro h
          have hn := rotation_norm
          simp [h] at hn
        have hd : denom a p.1 p.2 ≠ 0 := by
          intro h
          have := denom_re a p.1 p.2
          rw [h, Complex.zero_re] at this
          linarith
        field_simp
      · simp only [Complex.neg_re, Complex.add_re, rate_re]
        have hρ : 0 < ρ := by positivity
        have h1 : 0 < a / 2 + p.1 := by linarith [hx.1]
        have h2 : 0 < a / 2 + p.2 := by linarith [hy.1]
        exact neg_lt_zero.mpr (add_pos (mul_pos hρ h1) (mul_pos hρ h2))
    · simp [cornerKernel, feature, indicator_apply, hy]
  · simp [cornerKernel, feature, indicator_apply, hx]


private theorem kernel_comp (K F G : ℝ × ℝ → ℂ)
    (hK : MemLp K 2 volPair) (hF : MemLp F 2 volPair) (hG : MemLp G 2 volPair)
    (h : ∀ x y, K (x, y) = ∫ t, F (x, t) * G (t, y)) :
    integralKernelOp vol K hK = integralKernelOp vol F hF * integralKernelOp vol G hG := by
  rw [ContinuousLinearMap.mul_def]
  ext1 f
  apply Lp.ext
  filter_upwards [integralKernelOp_ae vol K hK f,
    integralKernelOp_ae vol F hF (integralKernelOp vol G hG f),
    KernelSections.kernel_section_memLp vol hF] with x hx hy hsec
  rw [hx, ContinuousLinearMap.comp_apply, hy]
  have hi : Integrable (Function.uncurry fun t y => F (x, t) * (G (t, y) * f y)) volPair := by
    have hv := hsec.star.coeFn_toLp
    have hsep := KernelSections.memLp_separated vol (hsec.star.toLp _) f
    apply (hG.integrable_mul hsep).congr
    filter_upwards [(quasiMeasurePreserving_fst (ν := vol)).ae hv] with p hp
    change G p * (conj ((hsec.star.toLp _) p.1) * f p.2) = _
    rw [hp]
    change G p * (star (star (F (x, p.1))) * f p.2) = F (x, p.1) * (G p * f p.2)
    rw [star_star]
    ring
  calc
    _ = ∫ y, ∫ t, F (x, t) * (G (t, y) * f y) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change K (x, y) * f y = ∫ t, F (x, t) * (G (t, y) * f y)
        rw [h, ← integral_mul_const]
        simp only [mul_assoc]
    _ = ∫ t, ∫ y, F (x, t) * (G (t, y) * f y) :=
      (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [integralKernelOp_ae vol G hG f] with t ht
      rw [ht, integral_const_mul]

/-- The zero-extended Cauchy corner on complex Lebesgue L² is trace class with a
homogeneous bound in the two lengths divided by the positive resolvent parameter. -/
theorem cauchy_corner_trace (a L R : ℝ) (ha : 0 < a) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ (hK : MemLp (cornerKernel a L R) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (cornerKernel a L R) hK)),
      traceNorm (integralKernelOp vol (cornerKernel a L R) hK) hT ≤
        1 / Real.sqrt 2 * Real.sqrt (Real.log (1 + 2 * L / a) * Real.log (1 + 2 * R / a)) := by
  let F : ℝ × ℝ → ℂ := fun p => feature 1 a L p.swap
  let G := feature rotation a R
  have hF : MemLp F 2 volPair :=
    (feature_memLp 1 norm_one ha).comp_measurePreserving measurePreserving_swap
  have hG : MemLp G 2 volPair := feature_memLp rotation rotation_norm ha
  have hK := corner_memLp (L := L) (R := R) ha
  have hFG := kernel_comp _ F G hK hF hG (fun x y => corner_feature a L R ha (x, y))
  have hAF := integralKernelOp_hilbertSchmidt vol F hF
  have hAG := integralKernelOp_hilbertSchmidt vol G hG
  have hprod := isTraceClass_mul_of_isHilbertSchmidt hAF hAG
  refine ⟨hK, hFG ▸ hprod, ?_⟩
  have hbF : (∫ p, ‖F p‖ ^ 2 ∂volPair) = ρ * Real.log (1 + 2 * L / a) :=
    (integral_prod_swap fun p => ‖feature 1 a L p‖ ^ 2).trans (feature_energy 1 norm_one ha hL)
  have hbG : (∫ p, ‖G p‖ ^ 2 ∂volPair) = ρ * Real.log (1 + 2 * R / a) :=
    feature_energy rotation rotation_norm ha hR
  let Line := Lp ℂ 2 vol
  let b := (exists_hilbertBasis ℂ Line).choose_spec.choose
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology Line := Lp.SecondCountableTopology
  have hb : ⇑b = ((↑) : (exists_hilbertBasis ℂ Line).choose → Line) :=
    (exists_hilbertBasis ℂ Line).choose_spec.choose_spec
  let : Countable (exists_hilbertBasis ℂ Line).choose :=
    (CountableBasisPort.countable_of_orthonormal (hb ▸ b.orthonormal)).to_subtype
  have htrace := traceNorm_mul_le_of_isHilbertSchmidt hAF hAG hprod b
  rw [integralKernelOp_basis_sq vol b, integralKernelOp_basis_sq vol b, hbF, hbG] at htrace
  have hρ : 0 ≤ ρ := by positivity
  have hlog : 0 ≤ Real.log (1 + 2 * L / a) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  calc
    _ = traceNorm (_ * _) hprod := by congr 1
    _ ≤ _ := htrace
    _ = _ := by
      rw [Real.sqrt_mul hρ, Real.sqrt_mul hρ, mul_mul_mul_comm, Real.mul_self_sqrt hρ,
        ← Real.sqrt_mul hlog, one_div]

end D5.S3.Analytic.Fourier.CauchyCornerTrace
