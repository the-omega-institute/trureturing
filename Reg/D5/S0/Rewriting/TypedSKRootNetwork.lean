import D5.S0.Rewriting.TypedSKRootNetwork
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKRootNetwork

open _root_.Complexity.StackMachine (Word)
open _root_.D5.S0.Computability
open _root_.D5.S0.Rewriting.TypedSKRootRewrite (Redex Subtree outputWord)
open _root_.D5.S0.Rewriting.TypedSKRootNetwork
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Nat (fun _ => Redex) (fun _ => Observation)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ fuel r => WordNetwork.run network fuel (load r))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (fuel : Nat) (r : Redex), Matches fuel r (O.readout () fuel r)

private def atom : Subtree := ⟨[false, false, false, false], 1, .leaf false 0⟩
private def variableTree : Subtree := ⟨[false, true, false, false], 1, .leaf true 0⟩

private def sample (tail : Word) : Redex :=
  .k [] variableTree variableTree atom atom tail

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨_, bad, _⟩ := (law (budget (sample [])) (sample [])).2 (Nat.le_refl _)
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  let l := sample [false]
  let r := sample [true]
  let fuel := max (budget l) (budget r)
  refine ⟨fuel, l, r, ?_⟩
  obtain ⟨t, ht, out₁⟩ := (network_run fuel l).2 (Nat.le_max_left _ _)
  obtain ⟨u, hu, out₂⟩ := (network_run fuel r).2 (Nat.le_max_right _ _)
  dsimp only [actual, realize]
  intro bad
  have same := Option.some.inj (ht.symm.trans (bad.trans hu))
  have coded := congrArg Prod.snd (Sum.inr.inj same)
  have decoded := congrArg WordNetwork.decodeTape coded
  rw [WordNetwork.decode_encode_tape, WordNetwork.decode_encode_tape] at decoded
  have equal := out₁.symm.trans
    ((congrArg Complexity.Tape.output (Option.some.inj decoded)).trans out₂)
  change [false, true, false, false, false] = [false, true, false, false, true] at equal
  cases equal

def family : Registration arena (type_of% @network_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@network_run, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@network_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKRootNetwork.network_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKRootNetwork.family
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
    (fun _ fuel r => WordNetwork.run network fuel (load r)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKRootNetwork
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
end Reg.D5.S0.Rewriting.TypedSKRootNetwork
