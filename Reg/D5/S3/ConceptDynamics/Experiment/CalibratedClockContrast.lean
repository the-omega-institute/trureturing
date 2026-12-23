import D5.S3.ConceptDynamics.Experiment.CalibratedClockContrast
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

noncomputable section

namespace Reg.D5.S3.ConceptDynamics.Experiment.CalibratedClockContrast

open _root_.D5.S3.ConceptDynamics.Experiment.CalibratedClockContrast (contrast contrast_interval_iff)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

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
  realize signature (fun _ _ value => value) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law obs :=
    ∀ (clock₀ clock₁ signal₀ signal₁ phaseCap calibration₀ calibration₁ residual₀ residual₁ value : ℝ)
      (_hphase : 0 ≤ phaseCap) (_hc₀ : 0 ≤ calibration₀) (_hc₁ : 0 ≤ calibration₁)
      (_hr₀ : 0 ≤ residual₀) (_hr₁ : 0 ≤ residual₁),
      (∃ phase e₀ e₁ r₀ r₁ : ℝ,
        |phase| ≤ phaseCap ∧ |e₀| ≤ calibration₀ ∧ |e₁| ≤ calibration₁ ∧
        |r₀| ≤ residual₀ ∧ |r₁| ≤ residual₁ ∧
        value = contrast clock₀ clock₁ (signal₀ + phase * (clock₀ + e₀) + r₀)
          (signal₁ + phase * (clock₁ + e₁) + r₁)) ↔
      |obs.readout () () value - contrast clock₀ clock₁ signal₀ signal₁| ≤
        phaseCap * (|clock₁| * calibration₀ + |clock₀| * calibration₁) +
        |clock₁| * residual₀ + |clock₀| * residual₁

private theorem erased_fails : ¬ arena.Law erased := by
  intro enforce
  have modified := enforce 0 1 1 0 0 0 0 0 0 1 le_rfl le_rfl le_rfl le_rfl le_rfl
  have impossible := modified.mp (by
    refine ⟨0, 0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [contrast])
  norm_num [erased, realize, contrast] at impossible

def family : Registration arena (type_of% (@contrast_interval_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@contrast_interval_iff, erased, erased_fails⟩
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

def valueRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@contrast_interval_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Experiment.CalibratedClockContrast.contrast_interval_iff.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Experiment.CalibratedClockContrast.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ value => value) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Experiment.CalibratedClockContrast
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ConceptDynamics.Experiment.CalibratedClockContrast
