import D5.S3.Geometry.ProbabilityTransport.JointContactMean
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum

/-! The attainment criterion detects a change in the budget used in its comparison. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointContactMean

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory
open _root_.CostTransport.JointContactMean

noncomputable section

private abbrev RadiusSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ ρ => ρ) (fun a => nomatch a)

private def rejected : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RadiusSignature
  Law O := ∀ (Q : Measure ℝ) (F : ℝ → ℝ) {a b d ρ : ℝ}
    (_hd : 0 < d) (_hρ : 0 < ρ) (_hFit : ∀ᵐ w ∂Q, |F w - (a + b*w)| ≤ d),
    (∃ u : ℝ → ℝ, Integrable u Q ∧ Integrable (fun w => u w*w) Q ∧
      Integrable (fun w => u w*F w) Q ∧ (∫ w, u w ∂Q) = 0 ∧
      (∫ w, u w*w ∂Q) = 0 ∧ (∫ w, |u w| ∂Q) ≤ ρ ∧
      (∫ w, u w*F w ∂Q) = O.readout () () ρ*d) ↔
    ∃ p n : ℝ → ℝ, ContactDensity Q (fun w => F w-(a+b*w)) d p ∧
      ContactDensity Q (fun w => F w-(a+b*w)) (-d) n ∧
      (∫ w, p w*w ∂Q) = ∫ w, n w*w ∂Q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law (0 : Measure ℝ) (fun _ => 0) (a := 0) (b := 0)
    (d := 1) (ρ := 1) zero_lt_one zero_lt_one (by simp)
  obtain ⟨p, _, hp, _, _⟩ := h.mp ⟨fun _ => 0, by simp [rejected, realize]⟩
  have hUnit := hp.unit
  simp at hUnit

def family : Registration arena (type_of% @exists_attainer_iff_common_mean) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_attainer_iff_common_mean,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(),0,1,zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_attainer_iff_common_mean) (Realization RadiusSignature) Unit Unit where
  unitName := `CostTransport.JointContactMean.exists_attainer_iff_common_mean.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointContactMean.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RadiusSignature (fun _ _ d => d) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointContactMean
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointContactMean
