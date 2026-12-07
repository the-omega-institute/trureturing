import D5.S3.Quantum.KineticMoments.KineticStressBudget
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

noncomputable section

namespace Reg.D5.S3.Quantum.KineticMoments.KineticStressBudget

open _root_.D5.S3.Quantum.KineticMoments.KineticStressBudget (pressure_trace_iff)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

open scoped BigOperators

universe u

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ pressure => pressure) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law obs :=
    ∀ {I : Type u} [Fintype I] [Nonempty I] (difference : I → ℝ) (pressure : ℝ),
      (∃ first second : I → ℝ, (∀ i, 0 ≤ first i ∧ 0 ≤ second i) ∧
        (∑ i, first i) = pressure ∧ (∑ i, second i) = pressure ∧
        ∀ i, first i - second i = difference i) ↔
      (∑ i, difference i) = 0 ∧ (∑ i, |difference i|) ≤ 2 * obs.readout () () pressure

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro enforce
  let difference : PUnit.{u + 1} → ℝ := fun _ => 0
  have modified := enforce difference (-1)
  have changedBound : (∑ i, difference i) = 0 ∧
      (∑ i, |difference i|) ≤ 2 * erased.readout () () (-1) := by
    simp [difference, erased, realize]
  have impossible := ((pressure_trace_iff difference (-1)).mp (modified.mpr changedBound)).2
  norm_num [difference] at impossible

def family : Registration arena.{u} (type_of% (@pressure_trace_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pressure_trace_iff.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erased, fun other h => (h (Subsingleton.elim other role)).elim, rfl, erased_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    norm_num [actual, realize]

def pressureRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pressure_trace_iff.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.KineticMoments.KineticStressBudget.pressure_trace_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.KineticMoments.KineticStressBudget.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ pressure => pressure) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.KineticMoments.KineticStressBudget
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.KineticMoments.KineticStressBudget
