import D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.QuantumDepth.AxisDephasing
open _root_.D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open Finset Matrix

private abbrev signature : Signature where
  Params := ℕ
  State _ := Matrix Cell Cell ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Matrix Cell Cell ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ => physicalWordOutput) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law r := ∀ (n : ℕ) (X : Matrix Cell Cell ℂ),
    r.readout () n X = sharedWordOutput n X

private def neutral : Cell := (0,0)

private def testState : Matrix Cell Cell ℂ :=
  diagonal (fun i => if i = neutral then 1 else 0)

private theorem neutral_gateEntry : ∀ p : Side × Side,
    twoCallEntry p.1 p.2 neutral neutral = 1 := by
  decide +kernel

private theorem test_nonzero :
    sharedWordOutput 0 testState neutral neutral = 1 := by
  have hside : (∑ a : Side, (sideLawAfterMore 0 a : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, sideLawAfterMore_mass, Complex.ofReal_one]
  have hdelta (i j : Cell) : testState i j = if i = neutral ∧ j = neutral then 1 else 0 := by
    by_cases hi : i = neutral <;> by_cases hj : j = neutral <;>
      simp [testState, Matrix.diagonal_apply, hi,hj, Ne.symm]
  rw [sharedWordOutput]
  simp only [hdelta, mul_ite, mul_one, mul_zero]
  have collapse (i : Cell) :
      (∑ j : Cell, if i = neutral ∧ j = neutral then
        ∑ a : Side, ∑ b : Side, ((sideLawAfterMore 0 a * sideLawAfterMore 0 b : ℝ) : ℂ) *
          ((twoCallEntry a b neutral i * twoCallEntry a b neutral j : ℚ) : ℂ)
        else 0) =
      if i = neutral then
        ∑ a : Side, ∑ b : Side, ((sideLawAfterMore 0 a * sideLawAfterMore 0 b : ℝ) : ℂ)
      else 0 := by
    by_cases hi : i = neutral
    · subst i
      have entry (a b : Side) := neutral_gateEntry (a,b)
      simp only [true_and, Finset.sum_ite_eq', mem_univ, ite_true, entry, mul_one, Rat.cast_one]
    · simp [hi]
  simp only [collapse, Finset.sum_ite_eq', mem_univ, ite_true]
  simp only [Complex.ofReal_mul, ← Finset.mul_sum, hside, mul_one]

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := congrArg (fun X : Matrix Cell Cell ℂ => X neutral neutral) (h 0 testState)
  change (0 : ℂ) = sharedWordOutput 0 testState neutral neutral at e
  rw [test_nonzero] at e
  norm_num at e

def source : Registration arena (type_of% @physicalWordOutput_eq_sharedWordOutput) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨physicalWordOutput_eq_sharedWordOutput, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j h
      change Unit at i j
      exact False.elim (h (Subsingleton.elim j i))
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨(0 : ℕ), (0 : Matrix Cell Cell ℂ), testState, ?_⟩
    intro h
    have e := congrArg (fun X : Matrix Cell Cell ℂ => X neutral neutral) h
    change physicalWordOutput 0 0 neutral neutral = physicalWordOutput 0 testState neutral neutral at e
    rw [physicalWordOutput_eq_sharedWordOutput, physicalWordOutput_eq_sharedWordOutput, test_nonzero] at e
    simp [sharedWordOutput] at e

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@physicalWordOutput_eq_sharedWordOutput) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities.physicalWordOutput_eq_sharedWordOutput.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => physicalWordOutput) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities
