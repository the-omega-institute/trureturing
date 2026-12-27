import D5.S0.Rewriting.TypedSKNormalizerReplay
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKNormalizerReplay

open _root_.D5.S0.Rewriting.TypedSKNormalizerReplay
open _root_.D5.S0.Rewriting.TypedSK (Ty Term HasType)
open _root_.D5.S0.Rewriting.TypedSKCodec (Bits encodeInput decodeInput decodeInput_encodeInput)
open _root_.D5.S0.Rewriting.TypedSKProofAcceptance (ReadError)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature (List Ty) (fun _ => Term) (fun _ => Nat → Except ReadError (Bool × Bits))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ Γ t => replay Γ t) (fun e => nomatch e)

private def exhausted : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ _ => .error .fuel) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term), Correct Γ t (O.readout () Γ t)

private def context : List Ty := [.atom 0, .atom 0]

private theorem visible (index : Nat) (typed : HasType context (.var index) (.atom 0)) :
    ∃ time, ∀ fuel, time ≤ fuel →
      replay context (.var index) fuel = .ok (true, encodeInput context (.var index)) := by
  obtain ⟨_, u, time, _, _, _, unique, _, read⟩ :=
    complete_replay context (.var index) (.atom 0) typed
  have same : Term.var index = u := unique 0 (.var index) rfl rfl
  subst u
  exact ⟨time, fun fuel enough => by rw [read, if_pos enough]⟩

private theorem exhausted_fails : ¬ arena.Law exhausted := by
  intro law
  obtain ⟨_, _, time, _, _, _, _, _, read⟩ := law context (.var 0) (.atom 0) (.var rfl)
  have bad := read time
  rw [if_pos (Nat.le_refl _)] at bad
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨context, .var 0, .var 1, ?_⟩
  dsimp only [actual, realize]
  intro equal
  obtain ⟨n, left⟩ := visible 0 (.var rfl)
  obtain ⟨m, right⟩ := visible 1 (.var rfl)
  have same := congrFun equal (max n m)
  rw [left _ (Nat.le_max_left n m), right _ (Nat.le_max_right n m)] at same
  have decoded := congrArg decodeInput (congrArg Prod.snd (Except.ok.inj same))
  rw [decodeInput_encodeInput, decodeInput_encodeInput] at decoded
  have impossible := congrArg Prod.snd (Option.some.inj decoded)
  cases impossible

def family : Registration arena (type_of% @complete_replay) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@complete_replay, exhausted, exhausted_fails⟩
  sensitivity := sensitivity arena.Law actual exhausted exhausted_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@complete_replay) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKNormalizerReplay.complete_replay.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKNormalizerReplay.family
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
    (fun _ Γ t => replay Γ t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKNormalizerReplay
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
end Reg.D5.S0.Rewriting.TypedSKNormalizerReplay
