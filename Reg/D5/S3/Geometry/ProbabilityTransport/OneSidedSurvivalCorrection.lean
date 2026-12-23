import D5.S3.Geometry.ProbabilityTransport.OneSidedSurvivalCorrection
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The optimizer and the competing profile must be compared to the residual at the same threshold. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.OneSidedSurvivalCorrection

open _root_.CostTransport.OneSidedSurvivalCorrection
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter
open scoped NNReal

noncomputable section

private abbrev ThresholdSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization ThresholdSignature :=
  realize ThresholdSignature (fun _ _ t => t) (fun a => nomatch a)

private def rejected : Realization ThresholdSignature :=
  realize ThresholdSignature (fun _ _ _ => 2) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := ThresholdSignature
  Law O := ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Δ : ℝ≥0) {c : ℝ} (_hc : 0 < c)
    (_hμ : ∀ᵐ w ∂μ, 0 < w ∧ w ≤ c) (_hν : ∀ᵐ w ∂ν, c ≤ w)
    (_hcapacity : ν.real univ ≤ (Δ : ℝ) * μ.real univ),
    ∃ q ∈ Icc 0 c, ∃ a ∈ Icc 0 (Δ : ℝ),
      let f : ℝ → ℝ :=
        (Ioi q).indicator (fun _ => (Δ : ℝ)) + ({q} : Set ℝ).indicator (fun _ => a)
      (∫ w, f w ∂μ) = ν.real univ ∧
      (∀ k : ℝ → ℝ, Measurable k → (∀ᵐ w ∂μ, 0 ≤ k w ∧ k w ≤ Δ) →
        (∫ w, k w ∂μ) = ν.real univ → ∀ t ≥ 0,
        |correction μ f t - correction ν (fun _ => 1) t| ≤
          |correction μ k t - correction ν (fun _ => 1) (O.readout () () t)|)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let μ : Measure ℝ := Measure.dirac 1
  let ν : Measure ℝ := Measure.dirac 2
  have hμ : ∀ᵐ w ∂μ, 0 < w ∧ w ≤ 1 := by
    norm_num [μ, ae_dirac_eq, eventually_pure]
  have hν : ∀ᵐ w ∂ν, (1 : ℝ) ≤ w := by
    norm_num [ν, ae_dirac_eq, eventually_pure]
  have hcap : ν.real univ ≤ ((1 : ℝ≥0) : ℝ) * μ.real univ := by
    simp [μ, ν, Measure.real_def]
  obtain ⟨q, _, a, _, _, hbound⟩ := law μ ν 1 (c := 1) zero_lt_one hμ hν hcap
  have hk : ∀ᵐ w ∂μ, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
    simp
  have hmass : (∫ _w, (1 : ℝ) ∂μ) = ν.real univ := by
    simp [μ, ν, Measure.real_def]
  have hh := hbound (fun _ => 1) measurable_const hk hmass 1 zero_le_one
  change |correction μ _ 1 - correction ν (fun _ => 1) 1| ≤
    |correction μ (fun _ => 1) 1 - correction ν (fun _ => 1) 2| at hh
  norm_num [correction, μ, ν, integral_dirac, max_def] at hh

def family : Registration arena (type_of% @exists_optimal_cutoff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_optimal_cutoff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_optimal_cutoff) (Realization ThresholdSignature) Unit Unit where
  unitName := `CostTransport.OneSidedSurvivalCorrection.exists_optimal_cutoff.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.OneSidedSurvivalCorrection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ThresholdSignature (fun _ _ t => t) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.OneSidedSurvivalCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "body", "arg", "body", "arg", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 17
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.OneSidedSurvivalCorrection
