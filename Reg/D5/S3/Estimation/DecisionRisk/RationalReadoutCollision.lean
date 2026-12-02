import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.DecisionRisk.RationalReadoutCollision
import Reg.Support.SingleDependentReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false
universe i k
namespace Reg.D5.S3.Estimation.DecisionRisk.RationalReadoutCollision

open _root_.D5.S3.Estimation.DecisionRisk.RationalReadoutCollision
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open Polynomial
open scoped BigOperators

set_option linter.checkUnivs false in
abbrev Params := Σ I : Type i, Σ K : Type k, Σ _ : Field K, Σ _ : Finset I,
  Σ _ : I → K[X], I → K[X]

def reading (p : Params.{i,k}) (w : p.1 → ℝ) : p.2.1 → p.2.1 → ℝ :=
  letI := p.2.2.1
  mass p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 w

set_option linter.checkUnivs false in
abbrev sig : Signature where
  Params := Params.{i,k}
  State p := p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.2.1 → p.2.1 → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig.{i,k} :=
  realize sig (fun _ p w => reading p w) (fun e => nomatch e)

def shifted : Realization sig.{i,k} :=
  realize sig (fun _ p w t z => letI := p.2.2.1; reading p w t (z+1)) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := sig.{i,k}
  Law R := ∀ {I : Type i} {K : Type k} [Field K] (s : Finset I) (P Q : I → K[X])
    (a b : I → ℝ) (i : I) (_hi : i ∈ s) (_hpos : b i < a i)
    (_distinct : ∀ j ∈ opponents s a b, cross P Q i j ≠ 0),
    (∀ t, ((Q i).eval t ≠ 0 ∧ ∀ j ∈ opponents s a b, (Q j).eval t ≠ 0) → t ∉ exceptional s P Q a b i →
      R.readout () ⟨I,K,inferInstance,s,P,Q⟩ b t ((P i).eval t / (Q i).eval t) <
        mass s P Q a t ((P i).eval t / (Q i).eval t)) ∧
    (exceptional s P Q a b i).card ≤ ∑ j ∈ opponents s a b, (cross P Q i j).natDegree ∧
    (∀ T : Finset K, (∀ t ∈ T, (Q i).eval t ≠ 0 ∧ ∀ j ∈ opponents s a b, (Q j).eval t ≠ 0) →
      (∀ t ∈ T, mass s P Q a t = mass s P Q b t) →
      T ⊆ exceptional s P Q a b i ∧
        T.card ≤ ∑ j ∈ opponents s a b, (cross P Q i j).natDegree)

private abbrev I := ULift.{i} Bool
private abbrev K := ULift.{k} ℚ
private def left : I.{i} := ⟨false⟩
private def right : I.{i} := ⟨true⟩
private def panel : Finset I.{i} := {left,right}
private def P (j : I.{i}) : K.{k}[X] := if j.down then 1 else 0
private def Q (_ : I.{i}) : K.{k}[X] := 1
private def A (j : I.{i}) : ℝ := if j.down then 1/3 else 2/3
private def B (j : I.{i}) : ℝ := if j.down then 2/3 else 1/3

private theorem left_ne_right : left.{i} ≠ right := by decide

private theorem opposite : opponents panel.{i} A B = {right} := by
  classical
  ext j
  rcases j with ⟨b⟩
  cases b <;> norm_num [opponents,panel,A,B,left,right]

private theorem distinct_curves : ∀ j ∈ opponents panel.{i} A B,
    cross P.{i,k} Q left j ≠ 0 := by
  intro j hj
  rw [opposite,Finset.mem_singleton] at hj
  subst j
  simp [cross,P,Q,left,right]

private theorem outside : (0:K.{k}) ∉ exceptional panel.{i} P Q A B left := by
  classical
  simp [exceptional,opposite,cross,P,Q,left,right]

private theorem masses :
    mass panel.{i} P Q A (0:K.{k}) 0 = 2/3 ∧
    mass panel.{i} P Q B (0:K.{k}) 0 = 1/3 ∧
    mass panel.{i} P Q B (0:K.{k}) 1 = 2/3 := by
  classical
  norm_num [mass,panel,left_ne_right,P,Q,A,B,left,right]

private theorem shifted_fails : ¬ arena.{i,k}.Law shifted := by
  intro h
  have bad := (h panel.{i} P.{i,k} Q A B left (by simp [panel])
    (by norm_num [A,B,left]) distinct_curves).1 0 (by simp [Q]) outside
  change mass panel P Q B (0:K.{k}) (_+1) < mass panel P Q A (0:K.{k}) _ at bad
  simp only [P,Q,left,Bool.false_eq_true,↓reduceIte,eval_zero,eval_one,zero_div,zero_add] at bad
  rw [masses.2.2,masses.1] at bad
  exact lt_irrefl _ bad

private theorem dependence : ObservationalDependence sig.{i,k} actual := by
  intro _
  let p : Params.{i,k} := ⟨I.{i},K.{k},inferInstance,panel,P,Q⟩
  refine ⟨p,A,B,?_⟩
  intro eq
  have bad := congrFun (congrFun eq (0:K.{k})) 0
  change mass panel P Q A (0:K.{k}) 0=mass panel P Q B (0:K.{k}) 0 at bad
  rw [masses.1,masses.2.1] at bad
  norm_num at bad

def evidence : Registration arena.{i,k} (type_of% (@rational_readout_collision.{i,k})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rational_readout_collision.{i,k},shifted,shifted_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨shifted,?_,rfl,shifted_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def massRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_readout_collision.{i,k}) (Realization sig.{i,k}) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.RationalReadoutCollision.rational_readout_collision.audit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.RationalReadoutCollision.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{i,k}⟩
  objectArena := .source ⟨arena.{i,k}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{i,k} ⟨evidence.{i,k}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{i,k} (fun _ p v => reading p v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.RationalReadoutCollision
    definition := none
    coordinates := #[0,1,3,4,5]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","fn","arg","body","body","body","fn","arg","fn","fn"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms massRegistration

end Reg.D5.S3.Estimation.DecisionRisk.RationalReadoutCollision
