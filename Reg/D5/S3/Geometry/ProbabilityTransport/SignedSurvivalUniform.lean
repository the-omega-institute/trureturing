import D5.S3.Geometry.ProbabilityTransport.SignedSurvivalUniform
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! A feasible tolerance is needed at the conclusion of the transfer. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.SignedSurvivalUniform

open _root_.CostTransport.SignedSurvivalUniform
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter
open scoped NNReal

noncomputable section

private abbrev ToleranceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization ToleranceSignature :=
  realize ToleranceSignature (fun _ _ e => e) (fun a => nomatch a)

private def rejected : Realization ToleranceSignature :=
  realize ToleranceSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := ToleranceSignature
  Law O := ∀ (μ Q : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ) (_hg : Integrable g Q) (Δ : ℝ≥0) {c : ℝ}
    (_hc : 0 < c) (_hμ : ∀ᵐ w ∂μ, 0 < w ∧ w ≤ c) (_hQ : ∀ᵐ w ∂Q, c ≤ w)
    (_hd : 0 ≤ ∫ w, g w ∂Q) (_hcapacity : (∫ w, g w ∂Q) ≤ (Δ : ℝ) * μ.real univ),
    ∃ q ∈ Icc 0 c, ∃ a ∈ Icc 0 (Δ : ℝ),
      let f : ℝ → ℝ :=
        (Ioi q).indicator (fun _ => (Δ : ℝ)) + ({q} : Set ℝ).indicator (fun _ => a)
      (∫ w, f w ∂μ) = (∫ w, g w ∂Q) ∧
      (∀ k : ℝ → ℝ, Measurable k → (∀ᵐ w ∂μ, 0 ≤ k w ∧ k w ≤ Δ) →
        (∫ w, k w ∂μ) = (∫ w, g w ∂Q) → ∀ ε ≥ 0,
        (∀ t ≥ 0, |correction μ k t - correction Q g t| ≤ ε) →
        ∀ t ≥ 0, |correction μ f t - correction Q g t| ≤ O.readout () () ε)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let μ : Measure ℝ := Measure.dirac 1
  let Q : Measure ℝ := Measure.dirac 2
  let g : ℝ → ℝ := fun _ => 1
  have hμ : ∀ᵐ w ∂μ, 0 < w ∧ w ≤ 1 := by
    norm_num [μ, ae_dirac_eq, eventually_pure]
  have hQ : ∀ᵐ w ∂Q, (1 : ℝ) ≤ w := by
    norm_num [Q, ae_dirac_eq, eventually_pure]
  have hd : 0 ≤ ∫ w, g w ∂Q := by simp [Q, g]
  have hcap : (∫ w, g w ∂Q) ≤ ((1 : ℝ≥0) : ℝ) * μ.real univ := by
    simp [μ, Q, g, Measure.real_def]
  obtain ⟨q, _, a, _, _, hbound⟩ := law μ Q g (integrable_const _) 1
    (c := 1) zero_lt_one hμ hQ hd hcap
  have hk : ∀ᵐ w ∂μ, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by simp
  have hmass : (∫ _w, (1 : ℝ) ∂μ) = ∫ w, g w ∂Q := by simp [μ, Q, g]
  have hfeasible (t : ℝ) (ht : 0 ≤ t) :
      |correction μ (fun _ => 1) t - correction Q g t| ≤ 1 := by
    simp only [correction, μ, Q, g, integral_dirac, one_mul, div_one]
    have hb₁ : max (1 - t) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have hb₂ : max (1 - t / 2) 0 ≤ 1 := max_le (by linarith) zero_le_one
    exact abs_le.mpr ⟨by linarith [le_max_right (1-t) 0], by linarith [le_max_right (1-t/2) 0]⟩
  have hh := hbound (fun _ => 1) measurable_const hk hmass 1 zero_le_one hfeasible 1 zero_le_one
  change |correction μ _ 1 - correction Q g 1| ≤ 0 at hh
  norm_num [correction, μ, Q, g, integral_dirac, max_def] at hh

def family : Registration arena (type_of% @exists_signed_uniform_cutoff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_signed_uniform_cutoff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_signed_uniform_cutoff) (Realization ToleranceSignature) Unit Unit where
  unitName := `CostTransport.SignedSurvivalUniform.exists_signed_uniform_cutoff.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.SignedSurvivalUniform.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ToleranceSignature (fun _ _ e => e) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.SignedSurvivalUniform
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "arg", "arg", "body", "arg", "body", "arg", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 19
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.SignedSurvivalUniform
