/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: Equal-cell phase convolution and monotonicity in the physical Cauchy width. -/

import D5.S3.Analytic.Fourier.ExponentialWindowComparison
import D5.S3.Quantum.Analysis.Hankel.CauchyCellPhaseAveraging
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity

open Filter Function MeasureTheory Real Set
open scoped ENNReal
open D5.S3.Quantum.Analysis.Hankel

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell
noncomputable section

/-- A wider one-sided exponential density is a mixture of the narrower density
and its convolution with the wider one. -/
private theorem density_scale_mixture_ordered {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    density b x = (a / b) * density a x +
      (1 - a / b) * (∫ t, density b t * density a (x - t)) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [ha.ne']
  have hb := ha.trans hab
  have hinv : b⁻¹ < a⁻¹ := inv_strictAnti₀ ha hab
  let C (r : ℝ) : ℝ → ℝ :=
    (Ioi 0).indicator (D5.S3.Analytic.Fourier.ExponentialWindowComparison.density r)
  have hc (w t : ℝ) : C w⁻¹ t = density w t := by
    by_cases ht : 0 < t
    · simp only [C, D5.S3.Analytic.Fourier.ExponentialWindowComparison.density, density,
        mem_Ioi, ht, indicator_of_mem, ite_eq_left]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm w⁻¹, mul_comm (-t) w⁻¹, mul_neg, neg_mul]
    · simp [C, density, ht]
  have hswap :
      (∫ t, C b⁻¹ t * C a⁻¹ (x - t)) = ∫ t, C a⁻¹ t * C b⁻¹ (x - t) := by
    rw [← integral_sub_left_eq_self (fun t => C b⁻¹ t * C a⁻¹ (x - t)) volume x]
    simp [mul_comm]
  have hrates :
      (∫ t, C a⁻¹ t * C b⁻¹ (x - t)) =
        (a⁻¹ * C b⁻¹ x - b⁻¹ * C a⁻¹ x) / (a⁻¹ - b⁻¹) :=
    D5.S3.Analytic.Fourier.ExponentialWindowComparison.causalDensity_convolution
      (inv_pos.mpr hb) hinv x
  have hconv := hswap.trans hrates
  simp only [hc] at hconv
  rw [hconv]
  have hweight : 1 - a / b = a * (a⁻¹ - b⁻¹) := by
    rw [mul_sub, mul_inv_cancel₀ ha.ne', div_eq_mul_inv]
  have hproduct (y : ℝ) : (1 - a / b) * (y / (a⁻¹ - b⁻¹)) = a * y := by
    rw [hweight, mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hinv.ne')]
  rw [hproduct]
  simp only [mul_sub, ← mul_assoc a, mul_inv_cancel₀ ha.ne', one_mul, div_eq_mul_inv]
  ring

/-- The signed scale identity holds at every real time for either ordering
of two positive widths. It is a convex mixture when a ≤ b. -/
theorem density_scale_mixture {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    density b x = (a / b) * density a x +
      (1 - a / b) * (∫ t, density b t * density a (x - t)) := by
  by_cases hab : a ≤ b
  · exact density_scale_mixture_ordered ha hab x
  have hs := density_scale_mixture_ordered hb (le_of_not_ge hab) x
  have hswap :
      (∫ t, density a t * density b (x - t)) = ∫ t, density b t * density a (x - t) := by
    rw [← integral_sub_left_eq_self (fun t => density a t * density b (x-t)) volume x]
    simp [mul_comm]
  rw [hswap] at hs
  field_simp [ha.ne'] at hs
  field_simp [hb.ne']
  linear_combination -hs

/-- The distribution of positive modulation times at cell width `b`. -/
noncomputable def exponentialMeasure (b : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (density b x))

theorem exponentialMeasure_probability {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (exponentialMeasure b) := by
  constructor
  rw [exponentialMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (canonicalDensity_integrable hb)
      (Eventually.of_forall (density_nonneg hb)),
    integral_canonicalDensity_eq_one hb, ENNReal.ofReal_one]

/-- At positive width the modulation time law and Lebesgue measure on the positive axis
have the same null sets. -/
theorem exponentialMeasure_ae_iff {b : ℝ} (hb : 0 < b) {Q : ℝ → Prop} :
    (∀ᵐ t ∂exponentialMeasure b, Q t) ↔ ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), Q t := by
  have hset : {t : ℝ | ENNReal.ofReal (density b t) ≠ 0} = Ioi (0 : ℝ) := by
    ext t
    by_cases ht : 0 < t
    · have h : 0 < density b t := by
        rw [density, ite_eq_left ht]
        exact div_pos (exp_pos _) hb
      simp [ht, h]
    · simp [density, ht]
  rw [exponentialMeasure, ae_withDensity_iff_ae_restrict (density_measurable b).ennreal_ofReal, hset]

theorem integral_exponentialMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b : ℝ} (hb : 0 < b) (g : ℝ → E) :
    (∫ t, g t ∂exponentialMeasure b) = ∫ t, density b t • g t := by
  rw [exponentialMeasure, integral_withDensity_eq_integral_toReal_smul
      (density_measurable b).ennreal_ofReal (ae_of_all _ fun t => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg hb _)]

private theorem unit_alias_mass_uniform {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    (∑' n : ℤ, density b (θ + (2 * π) * n)) ≤ (1 / b) / (1 - exp (-(2 * π) / b)) := by
  let P := 2 * π
  have hP : 0 < P := by dsimp [P]; positivity
  let r := toIocMod hP 0 θ
  let k := toIocDiv hP 0 θ
  have hr : r ∈ Ioc 0 P := by simpa only [r, zero_add] using toIocMod_mem_Ioc hP 0 θ
  have hrk : r + (k : ℝ) * P = θ := by
    simpa only [r, k, zsmul_eq_mul] using toIocMod_add_toIocDiv_zsmul hP 0 θ
  change (∑' n : ℤ, density b (θ + P * n)) ≤ _
  rw [← hrk]
  calc
    (∑' n : ℤ, density b (r + (k : ℝ) * P + P * n)) =
        ∑' n : ℤ, (fun j : ℤ => density b (r + P * j)) (Equiv.addRight k n) := by
      apply tsum_congr
      intro n
      simp only [Equiv.coe_addRight, Int.cast_add]
      congr 1
      ring
    _ = ∑' j : ℤ, density b (r + P * j) :=
      (Equiv.addRight k).tsum_eq (fun j : ℤ => density b (r + P * j))
    _ ≤ _ := by
      have h := aliasMass_eq_geometric hb hr
      unfold aliasMass at h
      change P * (∑' j : ℤ, density b (r + P * j)) =
        (P / b) * exp (-r / b) / (1 - exp (-P / b)) at h
      have hd : 0 < 1 - exp (-P / b) :=
        sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hP) hb))
      have hrExp : exp (-r / b) ≤ 1 :=
        exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.1.le) hb.le)
      apply le_of_mul_le_mul_left _ hP
      change P * (∑' j : ℤ, density b (r + P * j)) ≤ P * (1 / b / (1 - exp (-P / b)))
      calc
        _ = (P / b) * exp (-r / b) / (1 - exp (-P / b)) := h
        _ ≤ (P / b) / (1 - exp (-P / b)) := by
          apply div_le_div_of_nonneg_right _ hd.le
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hrExp (div_nonneg hP.le hb.le)
        _ = _ := by rw [← mul_div_assoc, ← mul_div_assoc, mul_one]


private def cauchyDensityConvolution (a b x : ℝ) : ℝ :=
  ∫ t, density b t * density a (x - t)

private def cauchyAliasProjection (f : ℝ → ℝ) (θ : ℝ) : TraceClass (Cell 1) :=
  ∑' n : ℤ, f (θ + (2 * π) * n) • unitCellProjection (θ + (2 * π) * n)

private theorem cauchyAliasProjection_convolution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    Integrable (fun t => modulation t (cauchyAliasProjection (density a) (θ - t)))
      (exponentialMeasure b) ∧
    cauchyAliasProjection (cauchyDensityConvolution a b) θ =
      ∫ t, modulation t (cauchyAliasProjection (density a) (θ - t)) ∂exponentialMeasure b := by
  let P := 2 * π
  have hP : 0 < P := by dsimp [P]; positivity
  let μ := exponentialMeasure b
  have : IsProbabilityMeasure μ := exponentialMeasure_probability hb
  let x (n : ℤ) := θ + P * n
  let F (n : ℤ) (t : ℝ) : TraceClass (Cell 1) := density a (x n - t) • unitCellProjection (x n)
  have hFa (n : ℤ) : AEStronglyMeasurable (F n) μ := by
    exact ((density_measurable a).comp (by fun_prop)).stronglyMeasurable.smul
      stronglyMeasurable_const |>.aestronglyMeasurable
  have hnorm (n : ℤ) (t : ℝ) : ‖F n t‖ₑ = ENNReal.ofReal (density a (x n - t)) := by
    rw [← ofReal_norm, show ‖F n t‖ = density a (x n - t) by
      dsimp only [F]
      rw [norm_smul, unitCellProjection_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (density_nonneg ha _)]]
  have hs (t : ℝ) : Summable (fun n : ℤ => density a (x n - t)) := by
    have h : ∀ n : ℤ, x n - t = θ - t + P * n := fun n => by dsimp [x]; ring
    simpa only [h] using aliasDensity_summable hP ha (θ - t)
  let C := (1 / a) / (1 - exp (-P / a))
  have hbound (t : ℝ) : (∑' n : ℤ, ‖F n t‖ₑ) ≤ ENNReal.ofReal C := by
    simp only [hnorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => density_nonneg ha _) (hs t)]
    apply ENNReal.ofReal_mono
    have h : ∀ n : ℤ, x n - t = θ - t + P * n := fun n => by dsimp [x]; ring
    simpa only [h] using unit_alias_mass_uniform ha (θ - t)
  have hsum : (∑' n : ℤ, ∫⁻ t, ‖F n t‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum fun n => (hFa n).enorm]
    exact ne_top_of_le_ne_top (by simp : (∫⁻ _ : ℝ, ENNReal.ofReal C ∂μ) ≠ ⊤)
      (lintegral_mono hbound)
  have hterm (n : ℤ) : (∫ t, F n t ∂μ) =
      cauchyDensityConvolution a b (x n) • unitCellProjection (x n) := by
    rw [integral_exponentialMeasure_eq hb]
    simp only [F, smul_smul]
    rw [integral_smul_const]
    rfl
  have hpoint (t : ℝ) : modulation t (cauchyAliasProjection (density a) (θ - t)) =
      ∑' n : ℤ, F n t := by
    unfold cauchyAliasProjection
    rw [(modulation t).map_tsum]
    · apply tsum_congr
      intro n
      have h : θ - t + P * (n : ℝ) = x n - t := by dsimp [x]; ring
      change modulation t (density a (θ - t + P * n) •
        unitCellProjection (θ - t + P * n)) = F n t
      rw [map_smul, h]
      rw [modulation_rankOne, sub_add_cancel]
    · apply Summable.of_norm
      have he (n : ℤ) : ‖density a (θ - t + P * n) • unitCellProjection (θ - t + P * n)‖ =
          density a (θ - t + P * n) := by
        rw [norm_smul, unitCellProjection_norm, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (density_nonneg ha _)]
      change Summable (fun n : ℤ => ‖density a (θ - t + P * n) •
        unitCellProjection (θ - t + P * n)‖)
      simpa only [he] using aliasDensity_summable hP ha (θ - t)
  simp only [hpoint]
  constructor
  · refine ⟨.tsum hFa, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun t => enorm_tsum_le_tsum_enorm) ?_
    rw [lintegral_tsum fun n => (hFa n).enorm]
    exact hsum.lt_top
  · rw [integral_tsum hFa hsum]
    simp only [hterm, cauchyAliasProjection, x, P]

private theorem compression_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => density a x • unitCellProjection x) := by
  apply (canonicalDensity_integrable ha).norm.mono'
  · exact ((density_measurable a).stronglyMeasurable.smul
      unitCellProjection_lipschitz.continuous.stronglyMeasurable).aestronglyMeasurable
  · exact ae_of_all _ fun x => by rw [norm_smul, unitCellProjection_norm, mul_one]


private def cauchyProjectionCompression (f : ℝ → ℝ) : TraceClass (Cell 1) :=
  ∫ x, f x • unitCellProjection x

private theorem cauchyProjectionCompression_convolution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cauchyProjectionCompression (cauchyDensityConvolution a b) =
      ∫ t, modulation t (cauchyProjectionCompression (density a)) ∂exponentialMeasure b := by
  let μ := exponentialMeasure b
  have : IsProbabilityMeasure μ := exponentialMeasure_probability hb
  let F (t x : ℝ) : TraceClass (Cell 1) := density a (x - t) • unitCellProjection x
  have hF_norm (t x : ℝ) : ‖F t x‖ = density a (x - t) := by
    dsimp only [F]
    rw [norm_smul, unitCellProjection_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (density_nonneg ha _)]
  have hmeas : StronglyMeasurable (uncurry F) := by
    exact ((density_measurable a).comp (measurable_snd.sub measurable_fst)).stronglyMeasurable.smul
      (unitCellProjection_lipschitz.continuous.comp continuous_snd).stronglyMeasurable
  have hi : Integrable (uncurry F) (μ.prod volume) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
    constructor
    · apply ae_of_all
      intro t
      change Integrable (F t) volume
      apply (integrable_norm_iff ((hmeas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).1
      change Integrable (fun x => ‖F t x‖) volume
      simp only [hF_norm]
      have hp : MeasurePreserving (fun x : ℝ => x + (-t)) volume volume :=
        measurePreserving_add_right _ _
      simpa only [sub_eq_add_neg, Function.comp_def] using hp.integrable_comp_of_integrable (canonicalDensity_integrable ha)
    · have hnorm (t : ℝ) : (∫ x, ‖F t x‖) = 1 := by
        simp only [hF_norm]
        let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (-t)
        have he : MeasurePreserving e (volume : Measure ℝ) volume := measurePreserving_add_right _ _
        rw [show (fun x => density a (x - t)) = (fun x => density a (e x)) by
          funext x
          rfl]
        rw [he.integral_comp' (density a), integral_canonicalDensity_eq_one ha]
      change Integrable (fun t => ∫ x, ‖F t x‖) μ
      simpa only [hnorm] using (integrable_const (1 : ℝ) : Integrable (fun _ => (1 : ℝ)) μ)
  have ht (t : ℝ) : modulation t (cauchyProjectionCompression (density a)) = ∫ x, F t x := by
    rw [cauchyProjectionCompression, ← (modulation t).integral_comp_comm (compression_integrable ha)]
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight t
    have he : MeasurePreserving e (volume : Measure ℝ) volume := measurePreserving_add_right _ _
    rw [← he.integral_comp' (F t)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change modulation t (density a x • unitCellProjection x) = F t (e x)
    rw [map_smul, modulation_rankOne]
    change density a x • unitCellProjection (x + t) =
      density a (x + t - t) • unitCellProjection (x + t)
    rw [add_sub_cancel_right]
  have hx (x : ℝ) : (∫ t, F t x ∂μ) = cauchyDensityConvolution a b x • unitCellProjection x := by
    rw [integral_exponentialMeasure_eq hb]
    simp only [F, smul_smul]
    rw [integral_smul_const]
    rfl
  simp only [ht]
  rw [integral_integral_swap hi]
  simp only [hx, cauchyProjectionCompression]

private theorem alias_summable {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Summable (fun n : ℤ => density a (θ + phasePeriod * n) •
      unitCellProjection (θ + phasePeriod * n)) := by
  apply Summable.of_norm
  have h (n : ℤ) : ‖density a (θ + phasePeriod * n) •
      unitCellProjection (θ + phasePeriod * n)‖ = density a (θ + phasePeriod * n) := by
    rw [norm_smul, unitCellProjection_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (density_nonneg ha _)]
  simpa only [h] using aliasDensity_summable positivePhasePeriod.out ha θ

private theorem cauchyField_convolution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    Integrable (fun t => modulation t (equalCellOscillation a (θ - t))) (exponentialMeasure b) ∧
      (phasePeriod • cauchyAliasProjection (cauchyDensityConvolution a b) θ -
        cauchyProjectionCompression (cauchyDensityConvolution a b) =
        ∫ t, modulation t (equalCellOscillation a (θ - t)) ∂exponentialMeasure b) := by
  let μ := exponentialMeasure b
  have := exponentialMeasure_probability hb
  let C := cauchyProjectionCompression (density a)
  let A (t : ℝ) := modulation t (cauchyAliasProjection (density a) (θ - t))
  let B (t : ℝ) := modulation t C
  have hF (t : ℝ) : modulation t (equalCellOscillation a (θ - t)) = phasePeriod • A t - B t := by
    change modulation t (phasePeriod • cauchyAliasProjection (density a) (θ - t) - C) = _
    rw [map_sub, map_smul]
  have hiA : Integrable A μ := (cauchyAliasProjection_convolution ha hb θ).1
  have hiB : Integrable B μ := by
    apply (integrable_const ‖C‖).mono'
    · exact (modulation_lipschitz.continuous.clm_apply continuous_const).aestronglyMeasurable
    · exact ae_of_all _ fun t => (modulation_norm t C).le
  constructor
  · simp only [hF]
    exact (hiA.fun_smul phasePeriod).sub hiB
  · rw [(cauchyAliasProjection_convolution ha hb θ).2, cauchyProjectionCompression_convolution ha hb]
    simp only [hF]
    rw [integral_sub (Integrable.fun_smul phasePeriod hiA) hiB, integral_smul]

private theorem equalCellOscillation_scale_mixture_of_density {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hscale : ∀ x, density b x = (a / b) * density a x +
      (1 - a / b) * cauchyDensityConvolution a b x) (θ : ℝ) :
    equalCellOscillation b θ =
      (a / b) • equalCellOscillation a θ +
      (1 - a / b) • (∫ t, modulation t (equalCellOscillation a (θ - t)) ∂exponentialMeasure b) := by
  rcases eq_or_ne a b with rfl | hab
  · simp [hb.ne']
  let α := a / b
  let β := 1 - α
  have hβ : β ≠ 0 := by
    intro h
    have hh : a / b = 1 := by dsimp [β, α] at h; linarith
    exact hab (by simpa using (div_eq_iff hb.ne').1 hh)
  have hp (x : ℝ) : density b x = α * density a x + β * cauchyDensityConvolution a b x :=
    hscale x
  have hf (x : ℝ) :
      cauchyDensityConvolution a b x • unitCellProjection x =
        β⁻¹ • (density b x • unitCellProjection x - α • (density a x • unitCellProjection x)) := by
    rw [hp, add_smul, mul_smul, mul_smul, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hβ, one_smul]
  have hi : Integrable (fun x => cauchyDensityConvolution a b x • unitCellProjection x) := by
    simpa only [hf, Pi.sub_apply] using Integrable.fun_smul β⁻¹ ((compression_integrable hb).sub
      (Integrable.fun_smul α (compression_integrable ha)))
  have hs : Summable (fun n : ℤ => cauchyDensityConvolution a b (θ + phasePeriod * n) •
      unitCellProjection (θ + phasePeriod * n)) := by
    simpa only [hf] using ((alias_summable hb θ).sub ((alias_summable ha θ).const_smul α)).const_smul β⁻¹
  rw [← (cauchyField_convolution ha hb θ).2]
  unfold equalCellOscillation cauchyAliasProjection cauchyProjectionCompression
  have hlin (x : ℝ) : density b x • unitCellProjection x =
      α • (density a x • unitCellProjection x) +
      β • (cauchyDensityConvolution a b x • unitCellProjection x) := by
    rw [hp, add_smul, mul_smul, mul_smul]
  conv_lhs =>
    simp only [hlin]
  rw [((alias_summable ha θ).const_smul α).tsum_add (hs.const_smul β),
    integral_add (Integrable.fun_smul α (compression_integrable ha)) (Integrable.fun_smul β hi)]
  rw [(alias_summable ha θ).tsum_const_smul α, hs.tsum_const_smul β]
  rw [integral_smul α (fun x => density a x • unitCellProjection x),
    integral_smul β (fun x => cauchyDensityConvolution a b x • unitCellProjection x)]
  simp only [smul_add, smul_sub, smul_smul]
  rw [mul_comm phasePeriod α, mul_comm phasePeriod β]
  module

local notation "ν" => (@AddCircle.haarAddCircle phasePeriod positivePhasePeriod)

/-- Every exponential slice is integrable, including the phase seam. -/
theorem modulatedPhaseSample_exponential_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (θ : PhaseCircle) : Integrable (fun t => modulatedPhaseSample a (t, θ)) (exponentialMeasure b) := by
  let φ := (AddCircle.measurableEquivIoc phasePeriod 0 θ).val
  have hφ : (φ : PhaseCircle) = θ := AddCircle.coe_equivIoc
  rw [← hφ]
  have h (t : ℝ) : modulatedPhaseSample a (t, (φ : PhaseCircle)) =
      modulation t (equalCellOscillation a (φ - t)) := by
    change modulation t (equalCellCircleField a ((φ : PhaseCircle) - (t : PhaseCircle))) = _
    rw [← QuotientAddGroup.mk_sub, equalCellCircleField_coe]
  simp only [h]
  exact (cauchyField_convolution ha hb φ).1

/-- At positive widths the broader signed phase field is the exact dilation
mixture of the narrower field and its exponential time average. -/
theorem equalCellCircleField_scale_mixture {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (θ : PhaseCircle) :
    equalCellCircleField b θ = (a / b) • equalCellCircleField a θ +
      (1 - a / b) • (∫ t, modulatedPhaseSample a (t, θ) ∂exponentialMeasure b) := by
  let φ := (AddCircle.measurableEquivIoc phasePeriod 0 θ).val
  have hφ : (φ : PhaseCircle) = θ := AddCircle.coe_equivIoc
  rw [← hφ, equalCellCircleField_coe, equalCellCircleField_coe]
  have h (t : ℝ) : modulatedPhaseSample a (t, (φ : PhaseCircle)) =
      modulation t (equalCellOscillation a (φ - t)) := by
    change modulation t (equalCellCircleField a ((φ : PhaseCircle) - (t : PhaseCircle))) = _
    rw [← QuotientAddGroup.mk_sub, equalCellCircleField_coe]
  simp_rw [h]
  exact equalCellOscillation_scale_mixture_of_density ha hb
    (density_scale_mixture ha hb) φ

/-- The profile at the larger width is bounded by the convex combination
of the original profile and the norm of its exponential average. -/
theorem profile_le_scale_average {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    profile b ≤ (a / b) * profile a + (1 - a / b) *
      (∫ θ, ‖∫ t, modulatedPhaseSample a (t, θ) ∂exponentialMeasure b‖ ∂ν) := by
  have hb : 0 < b := ha.trans_le hab
  have hα : 0 ≤ a / b := div_nonneg ha.le hb.le
  have hβ : 0 ≤ 1 - a / b :=
    sub_nonneg.mpr ((div_le_iff₀ hb).2 (by simpa only [one_mul] using hab))
  let μ := exponentialMeasure b
  let _ : IsProbabilityMeasure μ := exponentialMeasure_probability hb
  let f (θ : PhaseCircle) : ℝ := ‖equalCellCircleField a θ‖
  let g (θ : PhaseCircle) : ℝ := ‖∫ t, modulatedPhaseSample a (t, θ) ∂μ‖
  have hg : Integrable g ν := (modulatedPhaseSample_integrable ha μ).integral_prod_right.norm
  have hf : Integrable f ν := (equalCellCircleField_integrable ha).norm
  have hnorm (θ : PhaseCircle) :
      ‖equalCellCircleField b θ‖ ≤ (a / b) * f θ + (1 - a / b) * g θ := by
    rw [equalCellCircleField_scale_mixture ha hb θ]
    have h := norm_add_le
      ((a / b) • equalCellCircleField a θ)
      ((1 - a / b) • (∫ t, modulatedPhaseSample a (t, θ) ∂μ))
    simpa only [norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ] using h
  calc
    profile b ≤ ∫ θ, (a / b) * f θ + (1 - a / b) * g θ ∂ν :=
      integral_mono (equalCellCircleField_integrable hb).norm
        ((hf.const_mul _).add (hg.const_mul _)) hnorm
    _ = (a / b) * profile a + (1 - a / b) * ∫ θ, g θ ∂ν := by
      rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]
      rfl

theorem profile_antitoneOn : AntitoneOn profile (Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  have hpb : 0 < b := hb
  have hβ : 0 ≤ 1 - a / b :=
    sub_nonneg.mpr ((div_le_iff₀ hpb).2 (by simpa only [one_mul] using hab))
  let μ := exponentialMeasure b
  let _ : IsProbabilityMeasure μ := exponentialMeasure_probability hpb
  calc
    profile b ≤ (a / b) * profile a + (1 - a / b) *
        (∫ θ, ‖∫ t, modulatedPhaseSample a (t, θ) ∂μ‖ ∂ν) :=
      profile_le_scale_average ha hab
    _ ≤ (a / b) * profile a + (1 - a / b) * profile a := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hβ
      simpa only [μ, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] using
        phaseAverage_norm_le_profile ha μ
    _ = profile a := by ring

end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
