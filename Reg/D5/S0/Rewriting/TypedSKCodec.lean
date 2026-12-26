import D5.S0.Rewriting.TypedSKCodec
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S0.Rewriting.TypedSKCodec

open _root_.D5.S0.Rewriting.TypedSK
open _root_.D5.S0.Rewriting.TypedSKCodec
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

namespace Check

private abbrev readoutSignature : Signature :=
  signature (List Ty) (fun _ => Term) (fun _ => Result)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ Γ t => check Γ t) (fun e => nomatch e)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => Result.rejected) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term),
    O.readout () Γ t = (match infer Γ t with
      | none => .rejected
      | some a => .accepted a)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := law [] (.k (.atom 0) (.atom 0))
  change Result.rejected = Result.accepted _ at h
  cases h

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨[], .var 0, .k (.atom 0) (.atom 0), ?_⟩
  change check [] (.var 0) ≠ check [] (.k (.atom 0) (.atom 0))
  rw [check_eq_infer, check_eq_infer]
  intro h
  cases h

def family : Registration arena (type_of% @check_eq_infer) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@check_eq_infer, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@check_eq_infer) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCodec.check_eq_infer.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCodec.Check.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ Γ t => check Γ t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCodec
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Check

end
end Reg.D5.S0.Rewriting.TypedSKCodec
