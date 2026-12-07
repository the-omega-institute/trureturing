import D5.S3.ConceptDynamics.Experiment.CalibratedBinaryChannel
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

noncomputable section

namespace Reg.D5.S3.ConceptDynamics.Experiment.CalibratedBinaryChannel

open _root_.D5.S3.ConceptDynamics.Experiment.CalibratedBinaryChannel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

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
      (lo hi : ℝ) (_lo_nonnegative : 0 ≤ lo) (_ordered : lo < hi) (_hi_at_most_one : hi ≤ 1),
      (∃ (pL pH : ℝ) (zero one : I → ℝ),
        lo ≤ pL ∧ pL ≤ pH ∧ pH ≤ hi ∧ ProbabilityLaw zero ∧ ProbabilityLaw one ∧
        (∀ i, high i = mix pH zero one i) ∧ (∀ i, low i = mix pL zero one i)) ↔
      ∀ i, lo * obs.readout () ⟨I, i⟩ high ≤ hi * low i ∧
        (1 - hi) * low i ≤ (1 - lo) * high i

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
  have modified := enforce high low hh hl (1 / 2) 1 halfNonnegative halfLess le_rfl
  have erasedFits :
      ∀ i, (1 / 2 : ℝ) * erased.readout () ⟨ULift.{u} Bool, i⟩ high ≤ 1 * low i ∧
        (1 - 1 : ℝ) * low i ≤ (1 - 1 / 2) * high i := by
    intro i
    refine ⟨?_, ?_⟩
    · simpa [erased, realize] using hl.1 i
    · simpa only [sub_self, zero_mul] using
        mul_nonneg (show 0 ≤ 1 - (1 / 2 : ℝ) by norm_num) (hh.1 i)
  have original :=
    ((feasible_iff high low hh hl (1 / 2) 1 halfNonnegative halfLess le_rfl).mp
      (modified.mpr erasedFits) ⟨true⟩).1
  norm_num [high, low, pointMass] at original

def family : Registration arena.{u} (type_of% (@feasible_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_iff.{u}, erased, erased_fails⟩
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
      (@feasible_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Experiment.CalibratedBinaryChannel.feasible_iff.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Experiment.CalibratedBinaryChannel.family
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
    owner := `D5.S3.ConceptDynamics.Experiment.CalibratedBinaryChannel
    definition := none
    coordinates := #[0, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ConceptDynamics.Experiment.CalibratedBinaryChannel
