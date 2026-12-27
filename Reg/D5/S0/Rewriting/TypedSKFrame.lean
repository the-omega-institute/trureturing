import D5.S0.Rewriting.TypedSKFrame
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKFrame

open _root_.Complexity.StackMachine
open _root_.D5.S0.Rewriting.TypedSKFrame
open _root_.D5.S0.Rewriting.TypedSK (Ty Term)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature (List Ty) (fun _ => Term) (fun _ => Trace)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ Γ t => observe Γ t)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term), Correct Γ t (O.readout () Γ t)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := (law [] (.var 0)).1 (scanTime [] (.var 0))
  rw [if_pos (Nat.le_refl _)] at bad
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨[], .var 0, .var 1, ?_⟩
  dsimp only [actual, realize]
  intro bad
  let fuel := scanTime [] (.var 0)
  have same := congrArg (fun trace : Trace => trace.labels fuel) bad
  have first := (frame_run [] (.var 0)).1 fuel
  have second := (frame_run [] (.var 1)).1 fuel
  have small : ¬ scanTime [] (.var 1) ≤ fuel := by
    change ¬ 20 ≤ 18
    decide
  rw [if_pos (Nat.le_refl _)] at first
  rw [if_neg small] at second
  have clash := first.symm.trans (same.trans second)
  cases clash

def family : Registration arena (type_of% @frame_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frame_run, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frame_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKFrame.frame_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKFrame.family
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
    (fun _ Γ t => observe Γ t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKFrame
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Rewriting.TypedSKFrame
