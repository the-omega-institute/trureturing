import D5.S0.Rewriting.TypedSKRootRewrite
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKRootRewrite

open _root_.Complexity.StackMachine
open _root_.D5.S0.Rewriting.TypedSKRootRewrite
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Nat (fun _ => Redex) (fun _ => Option (Bool × Registers machine.stacks))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ fuel r => run machine fuel (entry r))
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
  Law O := ∀ (fuel : Nat) (r : Redex),
    O.readout () fuel r =
      @ite (Option (Bool × Registers machine.stacks)) (cost r ≤ fuel) (fuelDecision (cost r) fuel)
        (some (true, slots (outputWord r) [] [] [] [])) none

private theorem source_bridge : (type_of% @rewrite_run) ↔ arena.Law actual := by
  dsimp only [arena, actual, realize] <;>
    exact forall_congr' fun fuel => forall_congr' fun r => by
      rw [fuelDecision_eq (cost r) fuel] <;> rfl

private def atom : Subtree := ⟨[false, false, false, false], 1, .leaf false 0⟩
private def variableTree : Subtree := ⟨[false, true, false, false], 1, .leaf true 0⟩

private def sample (tail : Word) : Redex :=
  .k [] variableTree variableTree atom atom tail

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := law (cost (sample [])) (sample [])
  dsimp only [erased, realize] at bad
  rw [fuelDecision_eq, if_pos (Nat.le_refl _)] at bad
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨cost (sample [false]), sample [false], sample [true], ?_⟩
  dsimp only [actual, realize]
  rw [rewrite_run, rewrite_run, if_pos (Nat.le_refl _)]
  have bound : cost (sample [true]) ≤ cost (sample [false]) := Nat.le_refl _
  rw [if_pos bound]
  intro bad
  have same := congrArg (fun pair : Bool × Registers 4 => pair.2 0) (Option.some.inj bad)
  change [false, true, false, false, false] = [false, true, false, false, true] at same
  cases same

def family : Registration arena (type_of% @rewrite_run) where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@rewrite_run), erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rewrite_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKRootRewrite.rewrite_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKRootRewrite.family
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
    (fun _ fuel r => run machine fuel (entry r)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKRootRewrite
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Rewriting.TypedSKRootRewrite
