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

-- Match the kernel computation of Nat.ble in the fuel conditional.
private def fuelLE : @& Nat → @& Nat → Bool
  | .zero, _ => true
  | .succ _, .zero => false
  | .succ n, .succ m => fuelLE n m

private theorem fuelLE_eq (n m : Nat) : fuelLE n m = Nat.ble n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m => exact ih m

private theorem fuelLE_reflects (n m : Nat) : (fuelLE n m).Reflects (n ≤ m) := by
  rw [fuelLE_eq]
  exact (Nat.decLe n m).reflects_decide

private def fuelDecision (n m : Nat) : Decidable (n ≤ m) :=
  ⟨fuelLE n m, fuelLE_reflects n m⟩

private theorem fuelDecision_eq (n m : Nat) : fuelDecision n m = Nat.decLe n m :=
  Subsingleton.elim _ _

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (blocks : List Word), (∀ b ∈ blocks, Packet b) → ∀ (fuel : Nat),
    O.readout () fuel blocks =
      @ite (Option (Bool × Registers turn.stacks))
        (6 * blocks.flatten.length + 4 ≤ fuel) (fuelDecision (6 * blocks.flatten.length + 4) fuel)
        (some (true, slots blocks.reverse.flatten [] [])) none

private theorem source_bridge : (type_of% @turn_run) ↔ arena.Law actual := by
  dsimp only [arena, actual, realize] <;>
    exact forall_congr' fun blocks => forall_congr' fun _ => forall_congr' fun fuel => by
      rw [fuelDecision_eq (6 * blocks.flatten.length + 4) fuel]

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
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@turn_run), erased, erased_fails⟩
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
