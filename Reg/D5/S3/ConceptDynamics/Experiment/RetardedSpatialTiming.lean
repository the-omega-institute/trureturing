import D5.S3.ConceptDynamics.Experiment.RetardedSpatialTiming
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

open MeasureTheory

noncomputable section

namespace Reg.D5.S3.ConceptDynamics.Experiment.RetardedSpatialTiming

open _root_.D5.S3.ConceptDynamics.Experiment.RetardedSpatialTiming (spatial_shift_envelope)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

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
  realize signature (fun _ _ radius => radius) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law obs :=
    ∀ {Y : Type u} [MeasurableSpace Y] (μ : Measure Y)
      (localResponse : Y → ℝ → ℝ) (curvatureCap : Y → ℝ) (time radius : ℝ)
      (_radius_nonneg : 0 ≤ radius)
      (_curvature : ∀ᵐ y ∂μ, DifferentiableAt ℝ (localResponse y) time ∧
        ∀ step : ℝ, |step| ≤ radius →
          ContDiffOn ℝ 2 (localResponse y) (Set.uIcc time (time + step)) ∧
          ∀ s ∈ Set.uIcc time (time + step), |iteratedDeriv 2 (localResponse y) s| ≤ curvatureCap y)
      (_slope_integrable : Integrable (fun y => deriv (localResponse y) time) μ)
      (_cap_integrable : Integrable curvatureCap μ)
      (_response_integrable : ∀ offset : Y → ℝ, Measurable offset →
        (∀ᵐ y ∂μ, |offset y| ≤ radius) →
        Integrable (fun y => localResponse y (time + offset y)) μ),
      IsGreatest
        { value : ℝ | ∃ offset : Y → ℝ, Measurable offset ∧ (∀ᵐ y ∂μ, |offset y| ≤ radius) ∧
            (∫ y, offset y * deriv (localResponse y) time ∂μ) = value }
        (obs.readout () () radius * ∫ y, |deriv (localResponse y) time| ∂μ) ∧
      ∀ offset : Y → ℝ, Measurable offset → (∀ᵐ y ∂μ, |offset y| ≤ radius) →
        |(∫ y, localResponse y (time + offset y) ∂μ) - (∫ y, localResponse y time ∂μ) -
            (∫ y, offset y * deriv (localResponse y) time ∂μ)| ≤
          radius^2 / 2 * ∫ y, curvatureCap y ∂μ

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro enforce
  let μ : Measure (PUnit.{u + 1}) := Measure.dirac PUnit.unit
  have modified := enforce μ (fun _ t => t) (fun _ => 0) 0 1 zero_le_one
    (Filter.Eventually.of_forall (fun _ =>
      ⟨differentiableAt_id, fun _ _ =>
        ⟨contDiff_id.contDiffOn, fun s _ => by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_id'']
          simp⟩⟩))
    (by simp [μ]) (by simp)
    (fun _ _ _ => integrable_dirac (by simp))
  have admissible : (1 : ℝ) ∈
      { value : ℝ | ∃ offset : PUnit.{u + 1} → ℝ,
        Measurable offset ∧ (∀ᵐ y ∂μ, |offset y| ≤ 1) ∧
          (∫ y, offset y * deriv (fun t : ℝ => t) 0 ∂μ) = value } := by
    refine ⟨fun _ => 1, measurable_const, Filter.Eventually.of_forall (fun _ => by norm_num), ?_⟩
    simp [μ]
  have impossible := modified.1.2 admissible
  norm_num [erased, realize] at impossible

def family : Registration arena.{u} (type_of% (@spatial_shift_envelope.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spatial_shift_envelope.{u}, erased, erased_fails⟩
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

def radiusRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@spatial_shift_envelope.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Experiment.RetardedSpatialTiming.spatial_shift_envelope.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Experiment.RetardedSpatialTiming.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ radius => radius) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Experiment.RetardedSpatialTiming
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ConceptDynamics.Experiment.RetardedSpatialTiming
