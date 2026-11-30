/- GID: D5/S3/Weil/Analytic/NymanMellinL2
   generality: G
   mirror-B: D5/B/S3/Weil/Analytic/NymanMellinL2
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: Logarithmic coordinates identify the half-line L2 norm with Fourier energy. -/

import D5.S3.Observer.Hilbert.NymanTailCentering
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.MellinTransform

/-! The critical-line Mellin transform uses the logarithmic half-density. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Weil.Analytic.NymanMellinL2

open MeasureTheory Set Real
open scoped ContDiff FourierTransform SchwartzMap RealInnerProductSpace
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct (positiveMeasure)
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance (Carrier)
open D5.S3.Observer.Hilbert.NymanTailCentering (squared_norm_integral)

private theorem exp_pushforward :
    Measure.map Real.exp (volume.withDensity fun u => ENNReal.ofReal (Real.exp u)) =
      positiveMeasure := by
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure ℝ))
    (s := univ) (f := Real.exp)
    (f' := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp x))
    MeasurableSet.univ.nullMeasurableSet
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt.hasFDerivWithinAt)
    Real.exp_injective.injOn
  simpa only [Measure.restrict_univ, image_univ, range_exp, positiveMeasure,
    ContinuousLinearMap.det_smulRight, one_apply_eq_self, one_mul,
    abs_of_pos (exp_pos _)] using h

private theorem exp_quasiMeasurePreserving :
    QuasiMeasurePreserving Real.exp volume positiveMeasure := by
  refine ⟨Real.continuous_exp.measurable, ?_⟩
  rw [← exp_pushforward]
  have h : volume ≪ volume.withDensity (fun u => ENNReal.ofReal (Real.exp u)) :=
    withDensity_absolutelyContinuous' (by fun_prop)
      (Filter.Eventually.of_forall fun u => ENNReal.ofReal_ne_zero_iff.mpr (exp_pos u))
  exact h.map Real.continuous_exp.measurable

private def logWeight (f : ℝ → ℂ) (u : ℝ) : ℂ := Real.exp (u / 2) • f (Real.exp u)

private theorem norm_sq_logWeight (f : ℝ → ℂ) (u : ℝ) :
    ‖logWeight f u‖ ^ 2 = Real.exp u * ‖f (Real.exp u)‖ ^ 2 := by
  rw [logWeight, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_pow]
  rw [pow_two, ← Real.exp_add, show u / 2 + u / 2 = u by ring]

private theorem logWeight_memLp (f : Carrier) : MemLp (logWeight f) 2 volume := by
  have hf : AEStronglyMeasurable (fun u => f (Real.exp u)) volume :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving exp_quasiMeasurePreserving
  have hweight : Continuous fun u : ℝ => Real.exp (u / 2) :=
    Real.continuous_exp.comp (continuous_id.div_const 2)
  have hg : AEStronglyMeasurable (logWeight f) volume := hweight.aestronglyMeasurable.smul hf
  apply (memLp_two_iff_integrable_sq_norm hg).2
  simp_rw [norm_sq_logWeight]
  exact (integrable_comp_exp (fun x => ‖f x‖ ^ 2)).2
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f))

private def logWeightLp (f : Carrier) : Lp ℂ 2 (volume : Measure ℝ) :=
  (logWeight_memLp f).toLp _

private theorem logWeightLp_coe_ae (f : Carrier) :
    (logWeightLp f : ℝ → ℂ) =ᵐ[volume] logWeight f := MemLp.coeFn_toLp _

private theorem norm_logWeightLp (f : Carrier) : ‖logWeightLp f‖ = ‖f‖ := by
  have h : ‖logWeightLp f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [squared_norm_integral, squared_norm_integral f]
    calc
      (∫ u, ‖logWeightLp f u‖ ^ 2) = ∫ u, Real.exp u * ‖f (Real.exp u)‖ ^ 2 :=
        integral_congr_ae ((logWeightLp_coe_ae f).mono fun u hu => by
          change ‖logWeightLp f u‖ ^ 2 = _
          rw [hu, norm_sq_logWeight])
      _ = _ := integral_comp_exp (fun x => ‖f x‖ ^ 2)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le |>.antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

private def logarithmicIsometry : Carrier →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun := logWeightLp
  map_add' f g := by
    apply Lp.ext
    filter_upwards [logWeightLp_coe_ae (f + g), logWeightLp_coe_ae f, logWeightLp_coe_ae g,
      Lp.coeFn_add (logWeightLp f) (logWeightLp g),
      exp_quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g)]
      with u hfg hf hg hsum hsource
    simp only [hfg, hsum, logWeight, hf, hg, Pi.add_apply]
    simpa only [Function.comp_apply, Pi.add_apply, smul_add] using
      congrArg (fun z : ℂ => Real.exp (u / 2) • z) hsource
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [logWeightLp_coe_ae (c • f), logWeightLp_coe_ae f,
      Lp.coeFn_smul c (logWeightLp f), exp_quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)]
      with u hcf hf hsmul hsource
    simp only [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, logWeight]
    simp only [Function.comp_apply, Pi.smul_apply] at hsource
    rw [hsource, smul_comm]
  norm_map' := norm_logWeightLp

private theorem mellin_eq_fourier_logWeight (f : ℝ → ℂ) (ξ : ℝ) :
    mellin f ((1 / 2 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I) = 𝓕 (logWeight f) ξ := by
  rw [mellin, ← integral_comp_exp, fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [logWeight, ← Complex.coe_smul, ← Complex.coe_smul, ← mul_smul, ← mul_smul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos u).ne'),
    ← Complex.ofReal_log (exp_pos u).le, log_exp, Complex.ofReal_exp, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem integrable_logWeight {f : ℝ → ℂ}
    (hf : MellinConvergent f (1 / 2 : ℂ)) : Integrable (logWeight f) := by
  unfold MellinConvergent at hf
  have h := (integrable_comp_exp _).mpr hf
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  change Real.exp u • (((Real.exp u : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) •
    f (Real.exp u)) = logWeight f u
  rw [logWeight, ← Complex.coe_smul, ← Complex.coe_smul, ← mul_smul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos u).ne'),
    ← Complex.ofReal_log (exp_pos u).le, log_exp, Complex.ofReal_exp, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem fourier_l2_agrees (g : Lp ℂ 2 (volume : Measure ℝ))
    (hg : Integrable (g : ℝ → ℂ)) :
    (𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 (g : ℝ → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕 g)).locallyIntegrable (by norm_num)
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg).locallyIntegrable
  intro test hsmooth hcompact
  let testC : ℝ → ℂ := fun x => (test x : ℂ)
  have hC : ContDiff ℝ ∞ testC := Complex.ofRealCLM.contDiff.comp hsmooth
  have hCcompact : HasCompactSupport testC := hcompact.comp_left Complex.ofReal_zero
  let s : 𝓢(ℝ, ℂ) := hCcompact.toSchwartzMap hC
  have hp := congrArg (fun d : 𝓢'(ℝ, ℂ) => d s) (Lp.fourier_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hp
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (e := Real.fourierChar) (L := innerₗ ℝ) Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (s.integrable (μ := volume)) hg
  have hs (x : ℝ) : s x = (test x : ℂ) := rfl
  calc
    (∫ x, test x • (𝓕 g : Lp ℂ 2 (volume : Measure ℝ)) x) =
        ∫ x, (𝓕 s) x • g x := by
      simpa only [hs, Complex.coe_smul] using hp.symm
    _ = ∫ x, test x • 𝓕 (g : ℝ → ℂ) x := by
      have hL : (innerₗ ℝ).flip = innerₗ ℝ := by
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro y
        exact real_inner_comm x y
      rw [hL] at hflip
      change (∫ x, 𝓕 (s : ℝ → ℂ) x • g x) =
        ∫ x, s x • 𝓕 (g : ℝ → ℂ) x at hflip
      simp only [SchwartzMap.fourier_coe]
      simpa only [hs, Complex.coe_smul] using hflip

/-- The critical-line Mellin integral has the half-line squared norm in Fourier frequency
coordinates, provided the Mellin integral is absolutely convergent at its real midpoint. -/
theorem mellin_critical_norm_sq (f : Carrier) (hf : MellinConvergent (f : ℝ → ℂ) (1 / 2 : ℂ)) :
    (∫ ξ : ℝ, ‖mellin (f : ℝ → ℂ)
      ((1 / 2 : ℂ) - ((2 * π * ξ : ℝ) : ℂ) * Complex.I)‖ ^ 2) = ‖f‖ ^ 2 := by
  let g := logarithmicIsometry f
  have hrep : (g : ℝ → ℂ) =ᵐ[volume] logWeight f := logWeightLp_coe_ae f
  have hg : Integrable (g : ℝ → ℂ) := (integrable_logWeight hf).congr hrep.symm
  rw [← (logarithmicIsometry.norm_map f), ← Lp.norm_fourier_eq g, squared_norm_integral]
  apply integral_congr_ae
  filter_upwards [fourier_l2_agrees g hg] with ξ hξ
  rw [mellin_eq_fourier_logWeight, hξ, Real.fourier_congr_ae hrep ξ]

end D5.S3.Weil.Analytic.NymanMellinL2
