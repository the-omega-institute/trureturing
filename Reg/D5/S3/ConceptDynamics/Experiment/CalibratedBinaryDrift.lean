import D5.S3.ConceptDynamics.Experiment.CalibratedBinaryDrift
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

open scoped BigOperators

noncomputable section

namespace Reg.D5.S3.ConceptDynamics.Experiment.CalibratedBinaryDrift

open _root_.D5.S3.ConceptDynamics.Experiment.CalibratedBinaryChannel
open _root_.D5.S3.ConceptDynamics.Experiment.CalibratedBinaryDrift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.TotalVariation.Pinsker

universe u

abbrev signature : Signature where
  Params := Σ I : Type u, I
  State p := p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p high => high p.2) (fun e => nomatch e)

def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law obs :=
    ∀ {I : Type u} [Fintype I] (high low : I → ℝ)
      (_high_law : ProbabilityLaw high) (_low_law : ProbabilityLaw low)
      (lo hi : ℝ) (_hlo : 0 ≤ lo) (_ordered : lo < hi) (_hhi : hi ≤ 1) (budget : ℝ),
      (∃ (reference : I → ℝ) (pL pH : ℝ) (zero one : I → ℝ),
        lo ≤ pL ∧ pL ≤ pH ∧ pH ≤ hi ∧ ProbabilityLaw zero ∧ ProbabilityLaw one ∧
        (∀ i, reference i = mix pH zero one i) ∧ (∀ i, low i = mix pL zero one i) ∧
        totalVariation high reference ≤ budget) ↔
      max (∑ i, max (lowerMass lo hi (low i) - high i) 0)
          (∑ i, max (obs.readout () ⟨I, i⟩ high - upperMass lo hi (low i)) 0) ≤ budget

private def pointMass (atBin : ULift.{u} Bool) (i : ULift.{u} Bool) : ℝ :=
  if i = atBin then 1 else 0

private theorem pointMass_law (atBin : ULift.{u} Bool) : ProbabilityLaw (pointMass atBin) := by
  constructor
  · intro i
    unfold pointMass
    split <;> norm_num
  · simp [pointMass]

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro enforce
  let high := pointMass (⟨true⟩ : ULift.{u} Bool)
  let low := pointMass (⟨false⟩ : ULift.{u} Bool)
  have hh : ProbabilityLaw high := pointMass_law _
  have hl : ProbabilityLaw low := pointMass_law _
  have halfNonnegative : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have halfLess : (1 / 2 : ℝ) < 1 := by norm_num
  have lowerZero : (∑ i, max (lowerMass (1 / 2) 1 (low i) - high i) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply max_eq_right
    simpa [lowerMass] using hh.1 i
  have upperZero :
      (∑ i, max (erased.readout () ⟨ULift.{u} Bool, i⟩ high - upperMass (1 / 2) 1 (low i)) 0)
      = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply max_eq_right
    have upperNonnegative : 0 ≤ upperMass (1 / 2) 1 (low i) := by
      rw [upperMass, ite_eq_right (by norm_num), one_mul]
      exact div_nonneg (hl.1 i) halfNonnegative
    simpa [erased, realize] using upperNonnegative
  have modified := enforce high low hh hl (1 / 2) 1 halfNonnegative halfLess le_rfl 0
  have original := (within_budget_iff high low hh hl (1 / 2) 1 halfNonnegative halfLess le_rfl 0).mp
    (modified.mpr (by rw [lowerZero, upperZero, max_self]))
  have upperLe := (max_le_iff.mp original).2
  have trueLeSum :
      max (high ⟨true⟩ - upperMass (1 / 2) 1 (low ⟨true⟩)) 0 ≤
        ∑ i, max (high i - upperMass (1 / 2) 1 (low i)) 0 :=
    Finset.single_le_sum (f := fun i => max (high i - upperMass (1 / 2) 1 (low i)) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ (⟨true⟩ : ULift.{u} Bool))
  have contradicted := trueLeSum.trans upperLe
  norm_num [high, low, pointMass, upperMass] at contradicted

def family : Registration arena.{u} (type_of% (@within_budget_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@within_budget_iff.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erased, fun other h => (h (Subsingleton.elim other role)).elim, rfl, erased_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    refine ⟨⟨ULift.{u} Bool, ⟨true⟩⟩, pointMass ⟨false⟩, pointMass ⟨true⟩, ?_⟩
    norm_num [actual, realize, pointMass]

def upperRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@within_budget_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Experiment.CalibratedBinaryDrift.within_budget_iff.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Experiment.CalibratedBinaryDrift.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p high => high p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Experiment.CalibratedBinaryDrift
    definition := none
    coordinates := #[0, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "fn", "arg", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ConceptDynamics.Experiment.CalibratedBinaryDrift
