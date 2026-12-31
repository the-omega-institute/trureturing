import D5.S3.Observer.Budget.EqualityQueryTargetBudget
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registration for the equality-query target budget. -/

namespace Reg.D5.S3.Observer.Budget.EqualityQueryTargetBudget

open _root_.D5.S3.Observer.Budget.EqualityQueryTargetBudget (fiber largestFiber budget_iff)
open _root_.D5.S3.Observer.Budget.EqualityQueryScheduleNormalForm (equalityReadout)
open _root_.D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
  (PassiveProtocol runPassiveProtocol)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ k => k) (fun e => nomatch e)

private def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {α : Type u} {β : Type v} [DecidableEq α]
    (S : Finset α) (f : α → β) (k : ℕ),
    ((∃ P : PassiveProtocol α (fun _ => Bool),
      (∀ x ∈ S, (runPassiveProtocol equalityReadout P x).length ≤ k) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        runPassiveProtocol equalityReadout P x = runPassiveProtocol equalityReadout P y →
          f x = f y)) ↔ S.card - largestFiber S f ≤ R.readout () () k) ∧
    ((∃ Q ⊆ S, Q.card ≤ k ∧
      ∀ x ∈ S, ∀ y ∈ S,
        (∀ q ∈ Q, equalityReadout q x = equalityReadout q y) → f x = f y) ↔
      S.card - largestFiber S f ≤ k)

private theorem bad : ¬ arena.{u, v}.Law erased := by
  intro law
  let α := ULift.{u} Bool
  let β := ULift.{v} Bool
  let f (x : α) : β := ⟨x.down⟩
  let S : Finset α := Finset.univ
  have hs : S.card = 2 := by simp [S, α]
  have hc : largestFiber S f = 1 := by
    classical
    have h (x : α) : fiber S f (f x) = {x} := by
      obtain ⟨x⟩ := x
      ext y
      obtain ⟨y⟩ := y
      simp [fiber, f, S]
      constructor <;> intro h
      all_goals
        cases congrArg ULift.down h
        rfl
    simp only [largestFiber, h, Finset.card_singleton, S, Finset.sup_const Finset.univ_nonempty]
  have feasible := (budget_iff S f 1).1.mpr (by rw [hs,hc])
  have impossible := (law S f 1).1.mp feasible
  change S.card - largestFiber S f ≤ 0 at impossible
  omega

def source : Registration arena.{u, v} (type_of% @budget_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@budget_iff.{u, v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@budget_iff.{u, v}) (Realization sig) Unit Unit where
  unitName := .str ``budget_iff "audit"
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
  readout := some (realize sig (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Budget.EqualityQueryTargetBudget
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Observer.Budget.EqualityQueryTargetBudget
