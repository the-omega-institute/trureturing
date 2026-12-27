import D5.S3.ConceptDynamics.ExperimentDesign.SelectiveStoppingCost
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Group.ULift
import Mathlib.Order.ULift

/-! Source audit for the budget paid by a complete observation class. -/

set_option autoImplicit false

namespace Reg.D5.S3.ConceptDynamics.ExperimentDesign.SelectiveStoppingCost

open _root_.D5.S3.ConceptDynamics.ExperimentDesign.SelectiveStoppingCost
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Finset

universe u v w
noncomputable section

set_option linter.checkUnivs false in
private abbrev Params := Σ C : Type w, AddCommMonoid C

set_option linter.checkUnivs false in
private abbrev sig := _root_.Reg.Support.UniverseSingleReadout.signature
  Params.{w} (fun P => P.1) (fun P => P.1)

private def actual : Realization sig.{w} :=
  realize sig (fun _ _ k => k) (fun e => nomatch e)

private def rejected : Realization sig.{w} :=
  realize sig (fun _ ⟨C,hC⟩ _ =>
    let _ : AddCommMonoid C := hC
    0) (fun e => nomatch e)

open Classical in
private abbrev arena : Arena where
  signature := sig.{w}
  Law R := ∀ {I : Type u} {Y : ℕ → Type v} {C : Type w}
    [hC : AddCommMonoid C] [Fintype I] [Preorder C] [AddLeftMono C]
    (obs : (t : ℕ) → I → Y t) (L H : ℕ) (i : I) (keep : Set I) (cost : I → ℕ → C)
    (budget : C),
    (∀ p t, L ≤ t → t ≤ H → 0 ≤ cost p t) →
    (∀ p a b, L ≤ a → a ≤ b → b ≤ H → cost p b ≤ cost p a) →
    ((∃ rule : (t : ℕ) → Y t → Bool,
      firstStop obs rule L H i ≤ H ∧
      (∀ j ∈ keep, firstStop obs rule L H j = H + 1) ∧
      ∑ p, paid cost H p (firstStop obs rule L H p) ≤ budget) ↔
    ∃ t, L ≤ t ∧ t ≤ H ∧ (∀ j ∈ keep, obs t i ≠ obs t j) ∧
      (∑ p ∈ univ.filter (fun p => obs t p = obs t i), cost p t) ≤
        R.readout () ⟨C,hC⟩ budget)

private theorem rejected_not_law : ¬ arena.{u,v,w}.Law rejected.{w} := by
  classical
  let _ : AddLeftMono (ULift.{w} ℕ) :=
    ⟨fun _ _ _ h => Nat.add_le_add_left h _⟩
  intro h
  let obs (_ : ℕ) (_ : ULift.{u} Unit) : ULift.{v} Unit := ⟨()⟩
  let i : ULift.{u} Unit := ⟨()⟩
  let cost (_ : ULift.{u} Unit) (_ : ℕ) : ULift.{w} ℕ := ⟨1⟩
  let B : ULift.{w} ℕ := ⟨1⟩
  have nonnegative : ∀ p t, 0 ≤ t → t ≤ 0 → 0 ≤ cost p t := fun _ _ _ _ => by decide
  have ordered : ∀ p a b, 0 ≤ a → a ≤ b → b ≤ 0 → cost p b ≤ cost p a :=
    fun _ _ _ _ _ _ => le_rfl
  have yes := (feasible_iff obs 0 0 i ∅ cost B nonnegative ordered).mpr (by
    refine ⟨0, le_rfl, le_rfl, by simp, ?_⟩
    simp [obs, cost, B, one_nsmul])
  obtain ⟨t, _, _, _, bad⟩ := (h obs 0 0 i ∅ cost B nonnegative ordered).mp yes
  simp only [obs, cost, filter_const, ite_true, sum_const, card_univ, Fintype.card_ulift,
    Fintype.card_unit, one_nsmul] at bad
  exact (by decide : ¬ (1 : ℕ) ≤ 0) bad

def source : Registration arena.{u,v,w} (type_of% @feasible_iff.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_iff.{u,v,w}, rejected, rejected_not_law.{u,v,w}⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_not_law
  dependence := by
    intro _
    let C := ULift.{w} ℕ
    refine ⟨⟨C,inferInstance⟩, ⟨0⟩, ⟨1⟩, ?_⟩
    change (⟨0⟩ : C) ≠ ⟨1⟩
    decide

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@feasible_iff.{u,v,w}) (Realization sig.{w}) Unit Unit where
  unitName := .str ``feasible_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.ExperimentDesign.SelectiveStoppingCost
    definition := none
    coordinates := #[2,3]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body",
        "body","body","body","body","body","body","arg","arg","body","arg","arg","arg","arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ConceptDynamics.ExperimentDesign.SelectiveStoppingCost
