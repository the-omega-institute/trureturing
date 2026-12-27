import D5.S0.Rewriting.TypedSKTokenTurn
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKTokenTurn

open _root_.Complexity.StackMachine
open _root_.D5.S0.Rewriting.TypedSKTokenTurn
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Nat (fun _ => List Word) (fun _ => Option (Bool × Registers turn.stacks))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ fuel blocks => runInput turn fuel blocks.flatten)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (blocks : List Word), (∀ b ∈ blocks, Packet b) → ∀ (fuel : Nat),
    O.readout () fuel blocks =
      if 6 * blocks.flatten.length + 4 ≤ fuel then
        some (true, slots blocks.reverse.flatten [] [])
      else none

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := law [] (by simp) 4
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨4, [], [[true, true, true]], ?_⟩
  dsimp only [actual, realize]
  have valid : ∀ b ∈ [[true, true, true]], Packet b := by
    intro b hb
    have eq := List.mem_singleton.mp hb
    subst b
    exact .plain _ _ _ (.inl rfl)
  rw [turn_run [] (by simp), turn_run _ valid]
  intro bad
  cases bad

def family : Registration arena (type_of% @turn_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@turn_run, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@turn_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKTokenTurn.turn_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKTokenTurn.family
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
    (fun _ fuel blocks => runInput turn fuel blocks.flatten) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKTokenTurn
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Rewriting.TypedSKTokenTurn
