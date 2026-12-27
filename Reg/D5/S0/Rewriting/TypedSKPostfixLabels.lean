import D5.S0.Rewriting.TypedSKPostfixLabels
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKPostfixLabels

open _root_.Complexity.StackMachine
open _root_.D5.S0.Rewriting.TypedSKPostfixLabels
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Nat (fun _ => Input) (fun _ => Option (Bool × Registers traversal.stacks))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ fuel r => runInput traversal fuel r.bytes)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (fuel : Nat) (i : Input), Correct fuel i (O.readout () fuel i)

private def sample (n : Nat) : Input :=
  ⟨.var n, [], [false :: true :: false :: (List.replicate n true ++ [false])],
    by simp, .var n⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have bad := (law (cost (sample 0)) (sample 0)).1
  dsimp only [erased, realize] at bad
  rw [if_pos (Nat.le_refl _)] at bad
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  let fuel := max (cost (sample 0)) (cost (sample 1))
  refine ⟨fuel, sample 0, sample 1, ?_⟩
  dsimp only [actual, realize]
  have h₀ := (traversal_run fuel (sample 0)).1
  have h₁ := (traversal_run fuel (sample 1)).1
  rw [if_pos (Nat.le_max_left _ _)] at h₀
  rw [if_pos (Nat.le_max_right _ _)] at h₁
  intro bad
  have same := congrArg (fun pair : Bool × Registers 4 => pair.2 1)
    (Option.some.inj (h₀.symm.trans (bad.trans h₁)))
  change [false, true, false, false] = [false, true, false, true, false] at same
  cases same

def family : Registration arena (type_of% @traversal_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@traversal_run, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@traversal_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKPostfixLabels.traversal_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKPostfixLabels.family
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
    (fun _ fuel r => runInput traversal fuel r.bytes) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKPostfixLabels
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Rewriting.TypedSKPostfixLabels
