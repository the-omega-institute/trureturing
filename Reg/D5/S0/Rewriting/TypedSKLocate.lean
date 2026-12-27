import D5.S0.Rewriting.TypedSKLocate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKLocate

open _root_.Complexity.StackMachine
open _root_.D5.S0.Rewriting.TypedSKLocate
open _root_.D5.S0.Rewriting.TypedSKPostfixLabels (Input)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Nat (fun _ => Request) (fun _ => Option (Bool × Registers locate.stacks))

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ fuel r => run locate fuel (start r))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (i : Request), ∃ n, 0 < n ∧ ∀ fuel, AtThreshold i n fuel (O.readout () fuel i)

private def sample (n : Nat) : Request :=
  ⟨⟨.var n, [], [false :: true :: false :: (List.replicate n true ++ [false])],
    by simp, .var n⟩, leaf true n, .var n, by
      change ([false :: true :: false :: (List.replicate n true ++ [false])] : List (List Bool)).reverse.flatten =
        false :: true :: false :: (List.replicate n true ++ [false])
      simp only [List.reverse_singleton, List.flatten_cons, List.flatten_nil, List.append_nil]⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨n, _, h⟩ := law (sample 0)
  obtain ⟨b, r, _, bad⟩ := h n
  dsimp only [erased, realize] at bad
  rw [if_pos (Nat.le_refl _)] at bad
  cases bad

private theorem observed (index : Nat) :
    ∃ n, ∀ fuel, n ≤ fuel → run locate fuel (start (sample index)) =
      some (false, _root_.D5.S0.Rewriting.TypedSKRootRewrite.slots
        ((sample index).input.context ++ (sample index).input.packets).reverse.flatten [] [] [] []) := by
  obtain ⟨n, _, h⟩ := locate_run (sample index)
  refine ⟨n, ?_⟩
  intro fuel enough
  obtain ⟨b, r, out, eq⟩ := h fuel
  rw [if_pos enough] at eq
  rcases out with ⟨hb, _, hr⟩ | ⟨_, _, ⟨_, selectedTerm, _, chosen, _, _⟩, _⟩
  · rw [hb, hr] at eq
    exact eq
  · have impossible : Selected (.var index) selectedTerm := by
      simpa only [sample] using chosen
    cases impossible

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  obtain ⟨n, h₀⟩ := observed 0
  obtain ⟨m, h₁⟩ := observed 1
  refine ⟨max n m, sample 0, sample 1, ?_⟩
  dsimp only [actual, realize]
  intro bad
  have same := congrArg (fun pair : Bool × Registers 4 => pair.2 0)
    (Option.some.inj ((h₀ _ (Nat.le_max_left n m)).symm.trans
      (bad.trans (h₁ _ (Nat.le_max_right n m)))))
  simp [sample, _root_.D5.S0.Rewriting.TypedSKRootRewrite.slots, List.replicate_succ] at same

def family : Registration arena (type_of% @locate_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@locate_run, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@locate_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKLocate.locate_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKLocate.family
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
    (fun _ fuel r => run locate fuel (start r)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKLocate
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Rewriting.TypedSKLocate
