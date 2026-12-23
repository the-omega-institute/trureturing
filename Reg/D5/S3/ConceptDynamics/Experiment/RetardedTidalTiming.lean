import D5.S3.ConceptDynamics.Experiment.RetardedTidalTiming
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Fintype.OfMap
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace Reg.D5.S3.ConceptDynamics.Experiment.RetardedTidalTiming

open _root_.D5.S3.ConceptDynamics.Experiment.RetardedTidalTiming (readout timing_error)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe uY uJ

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
  realize signature (fun _ _ gain => gain) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law obs :=
    ∀ {Y : Type uY} {J : Type uJ} [MeasurableSpace Y] [Fintype J]
      (μ : Measure Y) (pathWeight travel offset envelope : Y → ℝ) (tap lag : J → ℝ)
      (gain : ℝ) (crossAcceleration crossSlope : Y → ℝ → ℝ) (time : ℝ)
      (_weight_nonneg : ∀ᵐ y ∂μ, 0 ≤ pathWeight y)
      (_slope_bound : ∀ᵐ y ∂μ, ∀ j s,
        s ∈ Set.uIcc (time - lag j - travel y) (time - lag j - travel y - offset y) →
        HasDerivAt (crossAcceleration y) (crossSlope y s) s ∧ |crossSlope y s| ≤ envelope y)
      (_reference_integrable : ∀ j,
        Integrable (fun y => pathWeight y * crossAcceleration y (time - lag j - travel y)) μ)
      (_shifted_integrable : ∀ j,
        Integrable (fun y =>
          pathWeight y * crossAcceleration y (time - lag j - travel y - offset y)) μ)
      (_budget_integrable : Integrable (fun y => pathWeight y * envelope y * |offset y|) μ),
      (∀ common : ℝ, (∀ y, offset y = common) →
        readout μ pathWeight travel tap lag gain (fun y s => crossAcceleration y (s - offset y))
            time =
          readout μ pathWeight travel tap lag gain crossAcceleration (time - common)) ∧
      |readout μ pathWeight travel tap lag gain (fun y s => crossAcceleration y (s - offset y)) time -
          readout μ pathWeight travel tap lag gain crossAcceleration time| ≤
        |obs.readout () () gain| * (∑ j, |tap j|) *
          ∫ y, pathWeight y * envelope y * |offset y| ∂μ

private theorem erased_fails : ¬ arena.{uY, uJ}.Law erased := by
  intro enforce
  have modified :=
    enforce (Y := PUnit.{uY + 1}) (J := PUnit.{uJ + 1}) (Measure.dirac PUnit.unit)
      (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0)
      1 (fun _ s => s) (fun _ _ => 1) 0
      (Filter.Eventually.of_forall (fun _ => zero_le_one))
      (Filter.Eventually.of_forall (fun _ _ s _ => ⟨hasDerivAt_id s, by norm_num⟩))
      (fun _ => by simp) (fun _ => by simp) (by simp)
  have h := modified.2
  norm_num [readout, erased, realize] at h

def family : Registration arena.{uY, uJ} (type_of% (@timing_error.{uY, uJ})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@timing_error.{uY, uJ}, erased, erased_fails⟩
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

def gainRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@timing_error.{uY, uJ}) (Realization signature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Experiment.RetardedTidalTiming.timing_error.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Experiment.RetardedTidalTiming.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{uY, uJ}⟩
  objectArena := .source ⟨arena.{uY, uJ}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{uY, uJ} ⟨family.{uY, uJ}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ gain => gain) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Experiment.RetardedTidalTiming
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ConceptDynamics.Experiment.RetardedTidalTiming
