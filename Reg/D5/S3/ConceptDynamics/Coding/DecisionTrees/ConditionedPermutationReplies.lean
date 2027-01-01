import D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationReplies
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registration for the conditioned permutation reply criterion. -/

namespace Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationReplies

open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationReplies
open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationRecovery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v

private abbrev sig := signature (Type u) id id

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ j => j) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ _ j => Classical.choice ⟨j⟩) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law read := ∀ {I : Type u} {Y : Type v} (R : Problem I Y)
    [Fintype I] [DecidableEq I] [DecidableEq Y] (p : Equiv.Perm I) (_ : Legal R p)
    (j : I) (_ : j ≠ R.b) (_ : j ≠ R.c),
    (∃ r, Retains R p (read.readout () I j) r) ↔
      j = R.a ∨ j = R.t ∨ (colors R p).card < (available R p).card

private abbrev Points := ULift.{u} (Fin 4)
private abbrev Labels := ULift.{v} (Fin 4)
private def model : Problem Points.{u} Labels.{v} where
  F _ := ⟨1⟩
  G i := ⟨i.down⟩
  a := ⟨0⟩
  b := ⟨1⟩
  c := ⟨2⟩
  t := ⟨0⟩
  ab := by decide
  ac := by decide
  bc := by decide
  tc := by decide

private theorem bad : ¬ arena.{u, v}.Law erased.{u} := by
  intro law
  let R := model.{u,v}
  let p := Equiv.refl Points.{u}
  have hp : Legal R p := by unfold Legal; decide
  have ha := (law R p hp R.a R.ab R.ac).2 (Or.inl rfl)
  have hb := (law R p hp ⟨3⟩ (by decide) (by decide)).1 ha
  rcases hb with h | h | h
  · exact (by decide : (⟨3⟩ : Points.{u}) ≠ R.a) h
  · exact (by decide : (⟨3⟩ : Points.{u}) ≠ R.t) h
  · exact (by decide : ¬ (colors R p).card < (available R p).card) h

def source : Registration arena.{u, v} (type_of% @full_reply_iff.{u, v}) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@full_reply_iff.{u, v}, erased.{u}, bad⟩
  sensitivity := sensitivity arena.Law actual.{u} erased.{u} bad
  dependence := fun _ => ⟨Points.{u}, ⟨0⟩, ⟨1⟩, by
    change (⟨0⟩ : Points.{u}) ≠ ⟨1⟩
    decide⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@full_reply_iff.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``full_reply_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ j => j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationReplies
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationReplies
