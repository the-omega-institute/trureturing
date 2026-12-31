import D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationRecovery
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationRecovery

open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationRecovery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v

private abbrev sig := signature (Type u) Equiv.Perm Equiv.Perm

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ p => p) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ I _ => Equiv.refl I) (fun e => nomatch e)

private abbrev Position := ULift.{u} (Fin 7)
private abbrev Label := ULift.{v} (Fin 4)

private def model : Problem Position.{u} Label.{v} where
  F x := ⟨match x.down.val with
    | 0 | 1 => 2
    | 4 | 5 => 0
    | _ => 1⟩
  G x := ⟨match x.down.val with
    | 0 => 2
    | 1 | 2 => 0
    | 3 | 4 => 3
    | _ => 1⟩
  a := ⟨0⟩
  b := ⟨1⟩
  c := ⟨2⟩
  t := ⟨3⟩
  ab := by decide
  ac := by decide
  bc := by decide
  tc := by decide

private def original : Equiv.Perm Position.{u} :=
  (Equiv.swap ⟨1⟩ ⟨4⟩).trans (Equiv.swap ⟨2⟩ ⟨5⟩)

private theorem model_caps : RightCaps model.{u,v} := by
  unfold RightCaps TwoColorCap
  decide

private theorem original_det : Determinate model.{u,v} original.{u} :=
  (determinate_iff model model_caps.2 original).mpr
    ⟨by unfold Legal; decide, by decide, by unfold ResidualCover; decide⟩

private theorem model_left_caps :
    LeftCap model.{u,v} (model.{u,v}.F (original.{u} model.{u,v}.b)) ∧
      LeftCap model.{u,v} (model.{u,v}.G (original.{u} model.{u,v}.b)) := by
  unfold LeftCap
  decide


private theorem dependence (r : Unit) :
    ∃ (I : Type u) (p q : Equiv.Perm I), actual.{u}.readout r I p ≠ actual.readout r I q := by
  let I := ULift.{u} Bool
  refine ⟨I, Equiv.refl I, Equiv.swap ⟨false⟩ ⟨true⟩, ?_⟩
  intro h
  have he := Equiv.congr_fun h (⟨false⟩ : I)
  change (⟨false⟩ : I) = Equiv.swap (⟨false⟩ : I) ⟨true⟩ ⟨false⟩ at he
  simp only [Equiv.swap_apply_left, ULift.up.injEq, Bool.false_eq_true] at he


namespace Cover

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law C := ∀ {I : Type u} {Y : Type v} (R : Problem I Y)
    [Fintype I] [DecidableEq I] [DecidableEq Y]
    (_ : TwoColorCap R) (p : Equiv.Perm I),
    Determinate R p ↔ Legal R p ∧ (R.t ≠ R.a ∧ R.t ≠ R.b) ∧
      ResidualCover R (C.readout () I p)

private theorem bad : ¬ arena.{u,v}.Law erased.{u} := by
  intro H
  have h := ((H model model_caps.2 original).mp original_det).2.2
  have hn : ¬ ResidualCover model.{u,v} (Equiv.refl Position.{u}) := by
    unfold ResidualCover
    decide
  exact hn h

def source : Registration arena.{u,v} (type_of% @determinate_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@determinate_iff.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@determinate_iff.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``determinate_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ p => p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationRecovery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cover


namespace LegalAnswer

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law C := ∀ {I : Type u} {Y : Type v} (R : Problem I Y)
    [Fintype I] [DecidableEq I] [DecidableEq Y]
    (_ : TwoColorCap R) (p : Equiv.Perm I) (_ : Determinate R p)
    (_ : LeftCap R (R.F (p R.b)) ∧ LeftCap R (R.G (p R.b))),
    (R.F (p R.b) ≠ R.G (p R.c) ∧ R.F (p R.b) ≠ R.G (p R.b) ∧
      R.G (p R.c) ≠ R.G (p R.b)) ∧
    ∀ d, (∃ q, Legal R q ∧ Conditioned R p q ∧ R.G (q R.c) = d) ↔
      d = R.F ((C.readout () I p) R.b) ∨ d = R.G (p R.c) ∨ d = R.G (p R.b)

private theorem bad : ¬ arena.{u,v}.Law erased.{u} := by
  intro H
  let d : Label.{v} := model.{u,v}.F (original.{u} model.{u,v}.b)
  have ht := ((legal_answers model model_caps.2 original original_det model_left_caps).2 d).mpr (Or.inl rfl)
  have h := ((H model model_caps.2 original original_det model_left_caps).2 d).mp ht
  have hn : ¬ (d = model.{u,v}.F model.{u,v}.b ∨ d = model.{u,v}.G (original.{u} model.{u,v}.c) ∨
      d = model.{u,v}.G (original.{u} model.{u,v}.b)) := by decide
  exact hn h

def source : Registration arena.{u,v} (type_of% @legal_answers.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@legal_answers.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@legal_answers.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``legal_answers "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ p => p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationRecovery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LegalAnswer


namespace DeterminateAnswer

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law C := ∀ {I : Type u} {Y : Type v} (R : Problem I Y)
    [Fintype I] [DecidableEq I] [DecidableEq Y]
    (_ : RightCaps R) (p : Equiv.Perm I) (_ : Determinate R p),
    (∀ d, (∃ q, Determinate R q ∧ Conditioned R p q ∧ R.G (q R.c) = d) ↔
      d = R.G ((C.readout () I p) R.c) ∨
        (d = R.F (p R.b) ∧ R.G (p R.b) = R.G (p R.t) ∧ R.F (p R.t) = R.G (p R.c))) ∧
    ∀ q, Determinate R q → Conditioned R p q → R.G (q R.c) ≠ R.G (p R.c) →
      q R.b = p R.t ∧ q R.t = p R.b

private theorem bad : ¬ arena.{u,v}.Law erased.{u} := by
  intro H
  let d : Label.{v} := model.{u,v}.G (original.{u} model.{u,v}.c)
  have h := ((H model model_caps original original_det).1 d).mp
    ⟨original, original_det, ⟨rfl, rfl⟩, rfl⟩
  have hn : ¬ (d = model.{u,v}.G model.{u,v}.c ∨
      (d = model.{u,v}.F (original.{u} model.{u,v}.b) ∧ model.{u,v}.G (original.{u} model.{u,v}.b) = model.{u,v}.G (original.{u} model.{u,v}.t) ∧
        model.{u,v}.F (original.{u} model.{u,v}.t) = model.{u,v}.G (original.{u} model.{u,v}.c))) := by decide
  exact hn h

def source : Registration arena.{u,v} (type_of% @determinate_answers.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@determinate_answers.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@determinate_answers.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``determinate_answers "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ p => p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationRecovery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "arg", "fn", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DeterminateAnswer

namespace ReplaceAnswer

private abbrev sig := signature (Type u) id id

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ j => j) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ _ j => Classical.choice ⟨j⟩) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law read := ∀ {I : Type u} {Y : Type v} (R : Problem I Y)
    [DecidableEq I] (p : Equiv.Perm I) {x : I}
    (_ : x ≠ p R.a ∧ x ≠ p R.b ∧ x ≠ p R.t)
    (_ : R.F (p R.b) ≠ R.G x) (_ : Legal R p),
    ∃ q, Legal R q ∧ Conditioned R p q ∧ q R.b = p R.b ∧
      q R.c = read.readout () I x

private abbrev Points := ULift.{u} (Fin 3)
private abbrev Labels := ULift.{v} Bool
private def model : Problem Points.{u} Labels.{v} where
  F _ := ⟨false⟩
  G _ := ⟨true⟩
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
  let p := Equiv.swap R.a (erased.{u}.readout () Points.{u} R.c)
  have hx : p R.c ≠ p R.a ∧ p R.c ≠ p R.b ∧ p R.c ≠ p R.t :=
    ⟨fun e => R.ac (p.injective e.symm), fun e => R.bc (p.injective e.symm),
      fun e => R.tc (p.injective e.symm)⟩
  have hp : Legal R p :=
    ⟨by change (⟨false⟩ : Labels.{v}) ≠ ⟨true⟩; decide,
      by change (⟨false⟩ : Labels.{v}) ≠ ⟨true⟩; decide⟩
  obtain ⟨q, _, hq, _, hc⟩ := law R p hx hp.2 hp
  have he : erased.{u}.readout () Points.{u} (p R.c) = p R.a := by
    unfold p
    rw [Equiv.swap_apply_left]
    rfl
  exact R.ac (q.injective (hq.1.trans (hc.trans he).symm))

def source : Registration arena.{u, v} (type_of% @replace_answer.{u, v}) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@replace_answer.{u, v}, erased.{u}, bad⟩
  sensitivity := sensitivity arena.Law actual.{u} erased.{u} bad
  dependence := fun _ => ⟨Points.{u}, ⟨0⟩, ⟨1⟩, by
    change (⟨0⟩ : Points.{u}) ≠ ⟨1⟩
    decide⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@replace_answer.{u, v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``replace_answer "audit"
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
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationRecovery
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReplaceAnswer

end

end Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationRecovery
