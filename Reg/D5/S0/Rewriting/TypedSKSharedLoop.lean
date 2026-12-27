import D5.S0.Rewriting.TypedSKSharedLoop
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKSharedLoop

open _root_.Complexity.StackMachine
open _root_.D5.S0.Computability
open _root_.D5.S0.Rewriting.TypedSKSharedLoop
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Nat (fun _ => Word) (fun _ => Observation)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ fuel r => WordNetwork.run network fuel (load r))
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (fuel : Nat) (w : Word), Matches fuel w (O.readout () fuel w)

private def v₀ : Word := [false, true, false, false]
private def v₁ : Word := [false, true, false, true, false]

private theorem sample (word : Word) (steps : Nat)
    (h : (runInput machine steps word).map (fun pair => (pair.1, pair.2 0)) =
      some (true, word)) :
    ∃ out : Bool × Registers 4, runInput machine steps word = some out ∧
      out.1 = true ∧ out.2 0 = word := by
  cases eq : runInput machine steps word with
  | none => rw [eq] at h; cases h
  | some out =>
    rw [eq] at h
    have same : (out.1, out.2 0) = (true, word) := Option.some.inj h
    exact ⟨out, rfl, congrArg Prod.fst same, congrArg Prod.snd same⟩

private theorem erased_fails : ¬ arena.Law erased := by
  obtain ⟨out, hr, _, _⟩ := sample v₀ 66 (by decide +kernel)
  intro law
  obtain ⟨_, bad, _⟩ := (law (budget v₀ 66) v₀).2 66 out hr (Nat.le_refl _)
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  let fuel := max (budget v₀ 66) (budget v₁ 78)
  refine ⟨fuel, v₀, v₁, ?_⟩
  obtain ⟨a, ha, _, va⟩ := sample v₀ 66 (by decide +kernel)
  obtain ⟨b, hb, _, vb⟩ := sample v₁ 78 (by decide +kernel)
  obtain ⟨t, ht, ta⟩ := (loop_run fuel v₀).2 66 a ha (Nat.le_max_left _ _)
  obtain ⟨u, hu, ub⟩ := (loop_run fuel v₁).2 78 b hb (Nat.le_max_right _ _)
  dsimp only [actual, realize]
  intro bad
  have same := Option.some.inj (ht.symm.trans (bad.trans hu))
  have coded := congrArg Prod.snd (Sum.inr.inj same)
  have decoded := congrArg WordNetwork.decodeTape coded
  rw [WordNetwork.decode_encode_tape, WordNetwork.decode_encode_tape] at decoded
  have equal := (ta.trans va).symm.trans
    ((congrArg Complexity.Tape.output (Option.some.inj decoded)).trans (ub.trans vb))
  cases equal

def family : Registration arena (type_of% @loop_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@loop_run, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@loop_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKSharedLoop.loop_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKSharedLoop.family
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
    owner := `D5.S0.Rewriting.TypedSKSharedLoop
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
end Reg.D5.S0.Rewriting.TypedSKSharedLoop
