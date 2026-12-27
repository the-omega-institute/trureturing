import D5.S0.Rewriting.TypedSKWordProgress
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKWordProgress

open _root_.D5.S0.Computability.WordNetwork (Config)
open _root_.D5.S0.Rewriting.TypedSK (Ty Term)
open _root_.D5.S0.Rewriting.TypedSKCodec (encodeInput)
open _root_.D5.S0.Rewriting.TypedSKSharedLoop (certificate original load)
open _root_.D5.S0.Rewriting.TypedSKWordProgress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature (List Ty) (fun _ => Term) (fun _ => Config)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ Γ t => load (encodeInput Γ t)) (fun e => nomatch e)

private def invalid : Config := ⟨4095, ⟨[], []⟩⟩

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => invalid) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term), Correct Γ t (O.readout () Γ t)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have sync : Synchronized [] (.var 0) invalid := (h [] (.var 0)).1
  obtain ⟨_, _, eq⟩ := sync
  have states := congrArg (fun c : Config => c.state.val) eq
  change 4095 = (certificate.image original.start).val at states
  rw [certificate.startZero] at states
  cases states

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨[], .var 0, .var 1, ?_⟩
  dsimp only [actual, realize]
  intro eq
  have widths := congrArg (fun c : Config => c.tape.right.length) eq
  change 13 = 14 at widths
  cases widths

def family : Registration arena (type_of% @word_progress) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@word_progress, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@word_progress) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKWordProgress.word_progress.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKWordProgress.family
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
    (fun _ Γ t => load (encodeInput Γ t)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKWordProgress
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Rewriting.TypedSKWordProgress
