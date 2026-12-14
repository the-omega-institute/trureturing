/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseL1
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: Bochner phase averaging contracts the full trace norm on integrable operator fields. -/

import D5.S3.Quantum.Analysis.Hankel.CauchyCellPhaseAveraging
import D5.S3.Quantum.Analysis.Hankel.CauchyCellScaleMixture
import Mathlib.MeasureTheory.Function.L1Space.Integrable

open Function MeasureTheory MeasureTheory.Measure Set
open D5.S3.Quantum.Analysis.TraceClass

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell

noncomputable section

local notation "ν" => (@AddCircle.haarAddCircle phasePeriod positivePhasePeriod)
local notation "S₁" => TraceClass (Cell 1)

private theorem phaseShift_measurePreserving (t : ℝ) :
    MeasurePreserving (MeasurableEquiv.addRight (-(t : PhaseCircle))) ν ν :=
  measurePreserving_add_right ν _

/-- The sample obtained by translating a phase field and modulating its value. -/
def phaseFieldSample (S : PhaseCircle → S₁) (z : ℝ × PhaseCircle) : S₁ :=
  modulation z.1 (S (z.2 - (z.1 : PhaseCircle)))

private theorem phaseFieldSample_integrable {S : PhaseCircle → S₁} (hS : Integrable S ν)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (phaseFieldSample S) (μ.prod ν) := by
  let shifted (z : ℝ × PhaseCircle) := S (z.2 - (z.1 : PhaseCircle))
  have hshift : Integrable shifted (μ.prod ν) :=
    (phaseTranslation_measurePreserving μ).integrable_comp_of_integrable (hS.comp_snd μ)
  let sampleInput (z : ℝ × PhaseCircle) : ℝ × S₁ := (z.1, shifted z)
  let applyModulation (z : ℝ × S₁) : S₁ := modulation z.1 z.2
  have hmod : Continuous applyModulation :=
    continuous_modulation_eval
  have ht : AEStronglyMeasurable (Prod.fst : ℝ × PhaseCircle → ℝ) (μ.prod ν) :=
    continuous_fst.aestronglyMeasurable
  have hinput : AEStronglyMeasurable sampleInput (μ.prod ν) :=
    ht.prodMk hshift.aestronglyMeasurable
  have hm : AEStronglyMeasurable (phaseFieldSample S) (μ.prod ν) := by
    change AEStronglyMeasurable (applyModulation ∘ sampleInput) (μ.prod ν)
    exact hmod.comp_aestronglyMeasurable hinput
  refine (integrable_norm_iff hm).mp ?_
  have hnorm (z : ℝ × PhaseCircle) : ‖phaseFieldSample S z‖ = ‖shifted z‖ :=
    modulation_norm z.1 (shifted z)
  simp only [hnorm]
  exact hshift.norm

/-- The phase average is integrable and its phase mean norm is bounded by the total mass. -/
private theorem phaseFieldAverage_integrable_norm_le {S : PhaseCircle → S₁}
    (hS : Integrable S ν) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun θ => ∫ t, phaseFieldSample S (t, θ) ∂μ) ν ∧
      (∫ θ, ‖∫ t, phaseFieldSample S (t, θ) ∂μ‖ ∂ν) ≤
        μ.real univ * ∫ θ, ‖S θ‖ ∂ν := by
  have hs := phaseFieldSample_integrable hS μ
  refine ⟨hs.integral_prod_right, ?_⟩
  calc
    _ ≤ ∫ θ, ∫ t, ‖phaseFieldSample S (t, θ)‖ ∂μ ∂ν :=
      integral_mono_ae hs.integral_prod_right.norm hs.norm.integral_prod_right
        (ae_of_all _ fun θ => norm_integral_le_integral_norm _)
    _ = μ.real univ * ∫ θ, ‖S θ‖ ∂ν := by
      rw [← integral_integral_swap hs.norm]
      have hinner (t : ℝ) : (∫ θ, ‖phaseFieldSample S (t, θ)‖ ∂ν) =
          ∫ θ, ‖S θ‖ ∂ν := by
        simp only [phaseFieldSample, modulation_norm, sub_eq_add_neg]
        exact (phaseShift_measurePreserving t).integral_comp' (fun θ => ‖S θ‖)
      simp only [hinner, integral_const, smul_eq_mul]

local notation "PhaseL1" => (PhaseCircle →₁[ν] S₁)

private theorem phaseFieldSample_congr {S T : PhaseCircle → S₁} (h : S =ᵐ[ν] T)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ θ ∂ν, (fun t => phaseFieldSample S (t, θ)) =ᵐ[μ] fun t => phaseFieldSample T (t, θ) := by
  have hproject : QuasiMeasurePreserving (Prod.snd : ℝ × PhaseCircle → PhaseCircle)
      (μ.prod ν) ν := quasiMeasurePreserving_snd
  have hshift := (phaseTranslation_measurePreserving μ).quasiMeasurePreserving.ae_eq_comp
    (hproject.ae_eq_comp h)
  have hsample : phaseFieldSample S =ᵐ[μ.prod ν] phaseFieldSample T := by
    filter_upwards [hshift] with z hz
    exact congrArg (modulation z.1) hz
  have hswap : QuasiMeasurePreserving (Prod.swap : PhaseCircle × ℝ → ℝ × PhaseCircle)
      (Measure.prod ν μ) (μ.prod ν) := measurePreserving_swap.quasiMeasurePreserving
  exact ae_ae_of_ae_prod (hswap.ae_eq_comp hsample)

private def phaseAverageFunction (μ : Measure ℝ) (S : PhaseCircle → S₁)
    (θ : PhaseCircle) : S₁ :=
  ∫ t, phaseFieldSample S (t, θ) ∂μ

private def phaseAverageClass (μ : Measure ℝ) [IsFiniteMeasure μ] (S : PhaseL1) : PhaseL1 :=
  ((phaseFieldAverage_integrable_norm_le (L1.integrable_coeFn S) μ).1).toL1
    (phaseAverageFunction μ S)

private theorem phaseAverageClass_ae (μ : Measure ℝ) [IsFiniteMeasure μ] (S : PhaseL1) :
    phaseAverageClass μ S =ᵐ[ν] phaseAverageFunction μ S :=
  Integrable.coeFn_toL1 _

private def phaseAverageLinear (μ : Measure ℝ) [IsFiniteMeasure μ] : PhaseL1 →ₗ[ℝ] PhaseL1 where
  toFun := phaseAverageClass μ
  map_add' S T := by
    apply Lp.ext
    have hST := phaseFieldSample_congr (Lp.coeFn_add S T) μ
    have hs := (phaseFieldSample_integrable (L1.integrable_coeFn S) μ).prod_left_ae
    have ht := (phaseFieldSample_integrable (L1.integrable_coeFn T) μ).prod_left_ae
    filter_upwards [phaseAverageClass_ae μ (S + T), phaseAverageClass_ae μ S,
      phaseAverageClass_ae μ T, Lp.coeFn_add (phaseAverageClass μ S) (phaseAverageClass μ T),
      hST, hs, ht] with θ hsum hS hT hclass hpoint hsi hti
    rw [hsum, hclass]
    change phaseAverageFunction μ (⇑(S + T)) θ = phaseAverageClass μ S θ + phaseAverageClass μ T θ
    rw [hS, hT, phaseAverageFunction, phaseAverageFunction, phaseAverageFunction, ← integral_add hsi hti]
    apply integral_congr_ae
    filter_upwards [hpoint] with t h
    rw [h]
    exact map_add _ _ _
  map_smul' c S := by
    apply Lp.ext
    have hCS := phaseFieldSample_congr (Lp.coeFn_smul c S) μ
    filter_upwards [phaseAverageClass_ae μ (c • S), phaseAverageClass_ae μ S,
      Lp.coeFn_smul c (phaseAverageClass μ S), hCS] with θ hCS' hS hclass hpoint
    simp only [RingHom.id_apply] at hclass ⊢
    rw [hCS', hclass]
    change phaseAverageFunction μ (⇑(c • S)) θ = c • phaseAverageClass μ S θ
    rw [hS, phaseAverageFunction, phaseAverageFunction, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [hpoint] with t h
    rw [h]
    exact (modulation t).map_smul c (S (θ - (t : PhaseCircle)))

private theorem phaseAverageClass_norm_le (μ : Measure ℝ) [IsFiniteMeasure μ] (S : PhaseL1) :
    ‖phaseAverageClass μ S‖ ≤ μ.real univ * ‖S‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm S]
  calc
    _ = ∫ θ, ‖phaseAverageFunction μ S θ‖ ∂ν := by
      apply integral_congr_ae
      filter_upwards [phaseAverageClass_ae μ S] with θ h using congrArg norm h
    _ ≤ _ := (phaseFieldAverage_integrable_norm_le (L1.integrable_coeFn S) μ).2

/-- Translate and modulate an arbitrary integrable trace-class field, then average in frequency. -/
private def phaseAverageFiniteL1 (μ : Measure ℝ) [IsFiniteMeasure μ] : PhaseL1 →L[ℝ] PhaseL1 :=
  (phaseAverageLinear μ).mkContinuous (μ.real univ) (phaseAverageClass_norm_le μ)

/-- The operator uses the Bochner integral of any representative almost everywhere. -/
private theorem phaseAverageFiniteL1_apply_ae (μ : Measure ℝ) [IsFiniteMeasure μ]
    {S : PhaseCircle → S₁} (hS : Integrable S ν) :
    phaseAverageFiniteL1 μ (hS.toL1 S) =ᵐ[ν] fun θ => ∫ t, phaseFieldSample S (t, θ) ∂μ := by
  have ht := phaseFieldSample_congr hS.coeFn_toL1 μ
  filter_upwards [phaseAverageClass_ae μ (hS.toL1 S), ht] with θ h hθ
  change phaseAverageClass μ (hS.toL1 S) θ = _
  rw [h]
  exact integral_congr_ae hθ

/-- Exponential Cauchy phase averaging on Bochner-integrable trace-class fields. -/
def phaseAverageL1 {c : ℝ} (hc : 0 < c) : PhaseL1 →L[ℝ] PhaseL1 := by
  letI := exponentialMeasure_probability hc
  exact phaseAverageFiniteL1 (exponentialMeasure c)

/-- Exponential phase averaging uses the displayed Bochner integral for every representative. -/
theorem phaseAverageL1_apply_ae {c : ℝ} (hc : 0 < c)
    {S : PhaseCircle → S₁} (hS : Integrable S ν) :
    phaseAverageL1 hc (hS.toL1 S) =ᵐ[ν]
      fun θ => ∫ t, density c t • phaseFieldSample S (t, θ) := by
  letI := exponentialMeasure_probability hc
  filter_upwards [phaseAverageFiniteL1_apply_ae (exponentialMeasure c) hS] with θ hθ
  change phaseAverageFiniteL1 (exponentialMeasure c) (hS.toL1 S) θ = _
  exact hθ.trans (integral_exponentialMeasure_eq hc _)

/-- The exponential phase averaging operator has norm at most one. -/
theorem phaseAverageL1_contraction {c : ℝ} (hc : 0 < c) :
    ‖phaseAverageL1 hc‖ ≤ 1 := by
  letI := exponentialMeasure_probability hc
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro S
  change ‖phaseAverageClass (exponentialMeasure c) S‖ ≤ _
  simpa using phaseAverageClass_norm_le (exponentialMeasure c) S

end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
