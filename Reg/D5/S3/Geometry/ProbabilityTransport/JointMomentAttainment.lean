import D5.S3.Geometry.ProbabilityTransport.JointMomentAttainment
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum

/-! The equality criterion detects a change in the budget used for the affine upper bound. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointMomentAttainment

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory
open _root_.CostTransport.JointMomentAttainment

noncomputable section

private abbrev RadiusSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ ρ => ρ) (fun a => nomatch a)

private def rejected : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ _ => 1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RadiusSignature
  Law O := ∀ (Q : Measure ℝ) (F u : ℝ → ℝ) {a b d ρ : ℝ}
    (_hd : 0 < d) (_hu : Integrable u Q)
    (_huw : Integrable (fun w => u w * w) Q)
    (_huF : Integrable (fun w => u w * F w) Q)
    (_hFit : ∀ᵐ w ∂Q, |F w - (a + b * w)| ≤ d)
    (_hZero : (∫ w, u w ∂Q) = 0) (_hTime : (∫ w, u w * w ∂Q) = 0)
    (_hBudget : (∫ w, |u w| ∂Q) ≤ ρ),
    (∫ w, u w * F w ∂Q) = O.readout () () ρ * d ↔
      (∫ w, |u w| ∂Q) = ρ ∧
        ∀ᵐ w ∂Q, (0 < u w → F w - (a + b * w) = d) ∧
          (u w < 0 → F w - (a + b * w) = -d)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law (0 : Measure ℝ) (fun _ => 0) (fun _ => 0) (a := 0) (b := 0)
    (d := 1) (ρ := 0) zero_lt_one (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)
  have hEqual := h.mpr (by simp)
  norm_num [rejected, realize] at hEqual

def family : Registration arena (type_of% @pairing_eq_budget_mul_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pairing_eq_budget_mul_iff,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(),0,1,zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairing_eq_budget_mul_iff) (Realization RadiusSignature) Unit Unit where
  unitName := `CostTransport.JointMomentAttainment.pairing_eq_budget_mul_iff.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointMomentAttainment.family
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
    owner := `D5.S3.Geometry.ProbabilityTransport.JointMomentAttainment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointMomentAttainment
