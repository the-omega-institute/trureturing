import D5.S3.Geometry.ProbabilityTransport.JointGlobalFit
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum

/-! The global pairing criterion detects a change in the comparison budget. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointGlobalFit

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory
open _root_.CostTransport.JointGlobalFit

noncomputable section

private abbrev RadiusSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ ρ => ρ) (fun a => nomatch a)

private def rejected : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ _ => -1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RadiusSignature
  Law O := ∀ (Q : Measure ℝ) [IsFiniteMeasure Q] (F : ℝ → ℝ) (_hF : Continuous F)
    {d ρ : ℝ} (_hd : 0 ≤ d) (_hρ : 0 < ρ),
    (∀ u : ℝ → ℝ, Integrable u Q → Integrable (fun w => u w*w) Q →
      Integrable (fun w => u w*F w) Q → (∫ w, u w ∂Q) = 0 →
      (∫ w, u w*w ∂Q) = 0 → (∫ w, |u w| ∂Q) ≤ ρ →
      (∫ w, u w*F w ∂Q) ≤ O.readout () () ρ*d) ↔
    ∀ x ∈ Q.support, ∀ y ∈ Q.support, ∀ z ∈ Q.support, x < y → y < z →
      |(z-y)*F x - (z-x)*F y + (y-x)*F z| ≤ 2*d*(z-x)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law (0 : Measure ℝ) (fun _ => 0) continuous_const
    (d := 1) (ρ := 1) zero_le_one zero_lt_one
  have hAll := h.mpr (by simp)
  have hZero := hAll (fun _ => 0) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)
  norm_num [rejected, realize] at hZero

def family : Registration arena (type_of% @all_pairings_le_iff_triples) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@all_pairings_le_iff_triples,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(),0,1,zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@all_pairings_le_iff_triples) (Realization RadiusSignature) Unit Unit where
  unitName := `CostTransport.JointGlobalFit.all_pairings_le_iff_triples.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointGlobalFit.family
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
    owner := `D5.S3.Geometry.ProbabilityTransport.JointGlobalFit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointGlobalFit
