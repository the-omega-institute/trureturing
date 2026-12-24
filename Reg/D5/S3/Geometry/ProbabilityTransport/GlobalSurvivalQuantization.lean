import D5.S3.Geometry.ProbabilityTransport.GlobalSurvivalQuantization
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Reg.Support.SingleDependentReadout

/-! Observe the transported density cap and the coupling-error multiplier. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.GlobalSurvivalQuantization

open _root_.CostTransport _root_.CostTransport.GlobalSurvivalQuantization
open _root_.CostTransport.ReciprocalMomentCorrection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open scoped NNReal

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ≥0) (fun _ => ℝ≥0)

private def actual : Realization signature :=
  realize signature (fun _ _ cap => cap) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev transportArena : Arena where
  signature := signature
  Law O := ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure (ℝ × ℝ)), IsCoupling π μ ν → ∀ {a : ℝ}, 0 < a →
    (∀ᵐ w ∂μ, a ≤ w) → (∀ᵐ v ∂ν, a ≤ v) →
    ∀ (h : ℝ → ℝ), AEMeasurable h μ → ∀ (Δ : ℝ≥0), (∀ᵐ w ∂μ, |h w| ≤ Δ) →
    ∃ k : ℝ → ℝ, Measurable k ∧ (∀ᵐ v ∂ν, |k v| ≤ (O.readout () () Δ : ℝ)) ∧
      (∫ v, k v ∂ν) = (∫ w, h w ∂μ) ∧
      (∫ v, max (k v) 0 ∂ν) ≤ (∫ w, max (h w) 0 ∂μ) ∧
      (∫ v, max (-k v) 0 ∂ν) ≤ (∫ w, max (-h w) 0 ∂μ) ∧
      ∀ t, 0 ≤ t → |correction μ h t - correction ν k t| ≤
        (Δ : ℝ) * ∫ z, |z.1 - z.2| / max z.1 z.2 ∂π

private abbrev infimumArena : Arena where
  signature := signature
  Law O := ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure (ℝ × ℝ)), IsCoupling π μ ν → ∀ {a : ℝ}, 0 < a →
    (∀ᵐ w ∂μ, a ≤ w) → (∀ᵐ v ∂ν, a ≤ v) →
    ∀ (Δ : ℝ≥0) (d pos neg : ℝ), (feasible μ Δ d pos neg).Nonempty →
    ∀ (R : ℝ → ℝ) {M : ℝ}, (∀ t, 0 ≤ t → |R t| ≤ M) →
    |sInf (errors μ Δ d pos neg R) - sInf (errors ν Δ d pos neg R)| ≤
      (O.readout () () Δ : ℝ) * ∫ z, |z.1 - z.2| / max z.1 z.2 ∂π

private theorem pointCoupling (w v : ℝ) :
    IsCoupling (Measure.dirac (w, v)) (Measure.dirac w) (Measure.dirac v) :=
  ⟨Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_snd _⟩

private theorem transport_rejected : ¬ transportArena.Law rejected := by
  intro law
  let μ := Measure.dirac (1 : ℝ)
  let ν := Measure.dirac (2 : ℝ)
  have hsμ : ∀ᵐ w ∂μ, (1 : ℝ) ≤ w := by simp [μ, ae_dirac_eq]
  have hsν : ∀ᵐ v ∂ν, (1 : ℝ) ≤ v := by norm_num [ν, ae_dirac_eq]
  obtain ⟨k, _, hcap, hmean, _, _, _⟩ := law μ ν (Measure.dirac (1, 2))
    (pointCoupling 1 2) (by norm_num) hsμ hsν (fun _ => 1) measurable_const.aemeasurable 1
    (Filter.Eventually.of_forall fun _ => by norm_num)
  change ∀ᵐ v ∂ν, |k v| ≤ (0 : ℝ) at hcap
  have hcap' : |k 2| ≤ 0 := by simpa [ν, ae_dirac_eq] using hcap
  have hk := abs_eq_zero.mp (le_antisymm hcap' (abs_nonneg _))
  simp [μ, ν, integral_dirac, hk] at hmean

private noncomputable def residual (t : ℝ) : ℝ := -max (1 - t) 0

private theorem dirac_feasible (x : ℝ) : (fun _ => (1 : ℝ)) ∈
    feasible (Measure.dirac x) 1 1 1 0 := by
  refine ⟨measurable_const.aemeasurable,
    Filter.Eventually.of_forall (fun _ => by norm_num), ?_, ?_, ?_⟩
  all_goals norm_num [integral_dirac]

private theorem infimum_rejected : ¬ infimumArena.Law rejected := by
  intro law
  let μ := Measure.dirac (1 : ℝ)
  let ν := Measure.dirac (2 : ℝ)
  have hsμ : ∀ᵐ w ∂μ, (1 : ℝ) ≤ w := by simp [μ, ae_dirac_eq]
  have hsν : ∀ᵐ v ∂ν, (1 : ℝ) ≤ v := by norm_num [ν, ae_dirac_eq]
  have hR (t : ℝ) (ht : 0 ≤ t) : |residual t| ≤ 1 := by
    rw [residual, abs_neg, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) zero_le_one
  have h := law μ ν (Measure.dirac (1, 2)) (pointCoupling 1 2) (by norm_num)
    hsμ hsν 1 1 1 0 ⟨_, dirac_feasible 1⟩ residual hR
  change |sInf (errors μ 1 1 1 0 residual) - sInf (errors ν 1 1 1 0 residual)| ≤
    (0 : ℝ) * (∫ z : ℝ × ℝ, |z.1 - z.2| / max z.1 z.2 ∂Measure.dirac (1, 2)) at h
  rw [zero_mul] at h
  have zero_error : sInf (errors μ 1 1 1 0 residual) ≤ 0 := by
    have hbelow : BddBelow (errors μ 1 1 1 0 residual) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      have hf1 : f 1 = 1 := by simpa [μ, integral_dirac] using hf.2.2.1
      change 0 ≤ sSup ((fun t => |residual t + correction μ f t|) '' Ici 0)
      have he : ((fun t => |residual t + correction μ f t|) '' Ici 0) = {0} := by
        ext e
        simp [residual, correction, μ, integral_dirac, hf1]
      simp [he]
    refine (csInf_le hbelow ⟨_, dirac_feasible 1, rfl⟩).trans ?_
    change sSup ((fun t => |residual t + correction μ (fun _ => 1) t|) '' Ici 0) ≤ 0
    have hne : ((fun t => |residual t + correction μ (fun _ => 1) t|) '' Ici 0).Nonempty :=
      ⟨_, 0, mem_Ici.mpr le_rfl, rfl⟩
    apply csSup_le hne
    rintro _ ⟨t, ht, rfl⟩
    simp [residual, correction, μ, integral_dirac]
  have positive_error : (1 / 2 : ℝ) ≤ sInf (errors ν 1 1 1 0 residual) := by
    apply le_csInf (s := errors ν 1 1 1 0 residual) ⟨_, _, dirac_feasible 2, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    have hf2 : f 2 = 1 := by simpa [ν, integral_dirac] using hf.2.2.1
    change (1 / 2 : ℝ) ≤ sSup ((fun t => |residual t + correction ν f t|) '' Ici 0)
    apply le_csSup
    · refine ⟨2, ?_⟩
      rintro _ ⟨t, (ht : 0 ≤ t), rfl⟩
      have hk : max (1 - t / 2) 0 ≤ 1 := max_le (by linarith) zero_le_one
      have hkn : |max (1 - t / 2) 0| ≤ 1 := by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact hk
      simpa [correction, ν, integral_dirac, hf2, one_add_one_eq_two]
        using (abs_add_le (residual t) (max (1 - t / 2) 0)).trans (add_le_add (hR t ht) hkn)
    · refine ⟨1, mem_Ici.mpr (by norm_num), ?_⟩
      norm_num [residual, correction, ν, integral_dirac, hf2]
  have he := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  linarith

def transportSource : Registration transportArena
    (type_of% @exists_uniform_survival_transport) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_uniform_survival_transport, rejected, transport_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    transportArena.Law actual rejected transport_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def transportAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_uniform_survival_transport) (Realization signature) Unit Unit where
  unitName :=
    `CostTransport.GlobalSurvivalQuantization.exists_uniform_survival_transport.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.GlobalSurvivalQuantization.transportSource
  realizationSource := none
  generated := false
  arena := .source ⟨transportArena⟩
  objectArena := .source ⟨transportArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transportArena ⟨transportSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ cap => cap) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.GlobalSurvivalQuantization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "fn",
        "arg", "body", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def infimumSource : Registration infimumArena (type_of% @infimal_error_stability) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@infimal_error_stability, rejected, infimum_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    infimumArena.Law actual rejected infimum_rejected
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def infimumAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@infimal_error_stability) (Realization signature) Unit Unit where
  unitName := `CostTransport.GlobalSurvivalQuantization.infimal_error_stability.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.GlobalSurvivalQuantization.infimumSource
  realizationSource := none
  generated := false
  arena := .source ⟨infimumArena⟩
  objectArena := .source ⟨infimumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source infimumArena ⟨infimumSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ cap => cap) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.GlobalSurvivalQuantization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn",
        "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.GlobalSurvivalQuantization
