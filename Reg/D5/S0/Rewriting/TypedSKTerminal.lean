import D5.S0.Rewriting.TypedSKTerminal
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKTerminal

open _root_.Complexity.StackMachine
open _root_.D5.S0.Rewriting.TypedSKTerminal
open _root_.D5.S0.Rewriting.TypedSK (Ty Term HasType)
open _root_.D5.S0.Rewriting.TypedSKCodec (encodeInput decodeInput decodeInput_encodeInput)
open _root_.D5.S0.Computability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature (List Ty) (fun _ => Term) (fun _ => Nat → _root_.D5.S0.Rewriting.TypedSKSharedLoop.Observation)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ Γ t => observe Γ t)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term), Correct Γ t (O.readout () Γ t)

private def ctx : List Ty := [.atom 0, .atom 0]

private theorem visible (i : Nat) (typed : HasType ctx (.var i) (.atom 0)) :
    ∃ (time : Nat) (tape : Complexity.Tape), tape.output = encodeInput ctx (.var i) ∧
      ∀ fuel, time ≤ fuel → observe ctx (.var i) fuel =
        some (.inr (true, WordNetwork.encodeTape tape)) := by
  obtain ⟨_, u, _, time, tape, _, _, _, unique, _, _, _, result, _, exactRun⟩ :=
    (terminal_run ctx (.var i)).2 (.atom 0) typed
  have eq : Term.var i = u := unique 0 (.var i) rfl rfl
  subst u
  refine ⟨time, tape, result, ?_⟩
  intro fuel enough
  rw [exactRun, if_pos enough]

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨_, _, _, time, _, _, _, _, _, _, _, _, _, _, exactRun⟩ :=
    (law ctx (.var 0)).2 (.atom 0) (.var rfl)
  have bad := exactRun time
  rw [if_pos (Nat.le_refl _)] at bad
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨ctx, .var 0, .var 1, ?_⟩
  dsimp only [actual, realize]
  intro bad
  obtain ⟨n, t, left, ht⟩ := visible 0 (.var rfl)
  obtain ⟨m, u, right, hu⟩ := visible 1 (.var rfl)
  have same := congrFun bad (max n m)
  have eq := (ht _ (Nat.le_max_left n m)).symm.trans (same.trans (hu _ (Nat.le_max_right n m)))
  have coded := congrArg Prod.snd (Sum.inr.inj (Option.some.inj eq))
  have decoded := congrArg WordNetwork.decodeTape coded
  rw [WordNetwork.decode_encode_tape, WordNetwork.decode_encode_tape] at decoded
  have words := left.symm.trans
    ((congrArg Complexity.Tape.output (Option.some.inj decoded)).trans right)
  have terms := congrArg decodeInput words
  rw [decodeInput_encodeInput, decodeInput_encodeInput] at terms
  have impossible := congrArg Prod.snd (Option.some.inj terms)
  cases impossible

def family : Registration arena (type_of% @terminal_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@terminal_run, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@terminal_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKTerminal.terminal_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKTerminal.family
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
    owner := `D5.S0.Rewriting.TypedSKTerminal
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
end Reg.D5.S0.Rewriting.TypedSKTerminal
