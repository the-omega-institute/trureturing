import D5.S3.ConceptDynamics.Experiment.RetardedTidalTaylor
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fintype.OfMap
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace Reg.D5.S3.ConceptDynamics.Experiment.RetardedTidalTaylor

open _root_.D5.S3.ConceptDynamics.Experiment.RetardedTidalTiming (readout)
open _root_.D5.S3.ConceptDynamics.Experiment.RetardedTidalTaylor (common_shift_remainder)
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
      (μ : Measure Y) (pathWeight travel envelope : Y → ℝ) (tap lag : J → ℝ)
      (gain : ℝ) (source : Y → ℝ → ℝ) (time shift : ℝ)
      (_weight_nonneg : ∀ᵐ y ∂μ, 0 ≤ pathWeight y)
      (_curvature : ∀ᵐ y ∂μ, ∀ j,
        DifferentiableAt ℝ (source y) (time - lag j - travel y) ∧
        ContDiffOn ℝ 2 (source y)
          (Set.uIcc (time - lag j - travel y) (time + shift - lag j - travel y)) ∧
        ∀ s ∈ Set.uIcc (time - lag j - travel y) (time + shift - lag j - travel y),
          |iteratedDeriv 2 (source y) s| ≤ envelope y)
      (_reference_integrable : ∀ j,
        Integrable (fun y => pathWeight y * source y (time - lag j - travel y)) μ)
      (_shifted_integrable : ∀ j,
        Integrable (fun y => pathWeight y * source y (time + shift - lag j - travel y)) μ)
      (_slope_integrable : ∀ j,
        Integrable (fun y => pathWeight y * deriv (source y) (time - lag j - travel y)) μ)
      (_envelope_integrable : Integrable (fun y => pathWeight y * envelope y) μ),
      |readout μ pathWeight travel tap lag gain source (time + shift) -
          readout μ pathWeight travel tap lag gain source time -
          shift * readout μ pathWeight travel tap lag gain (fun y => deriv (source y)) time| ≤
        |obs.readout () () gain| * (∑ j, |tap j|) *
          (shift^2 / 2 * ∫ y, pathWeight y * envelope y ∂μ)

private theorem erased_fails : ¬ arena.{uY, uJ}.Law erased := by
  intro enforce
  have quadratic : ContDiff ℝ 2 (fun s : ℝ => s ^ 2) := contDiff_id.pow 2
  have modified :=
    enforce (Y := PUnit.{uY + 1}) (J := PUnit.{uJ + 1}) (Measure.dirac PUnit.unit)
      (fun _ => 1) (fun _ => 0) (fun _ => 2) (fun _ => 1) (fun _ => 0)
      1 (fun _ s => s ^ 2) 0 1
      (Filter.Eventually.of_forall (fun _ => zero_le_one))
      (Filter.Eventually.of_forall (fun _ _ =>
        ⟨(hasDerivAt_pow 2 _).differentiableAt, quadratic.contDiffOn,
          fun s _ => by norm_num [iteratedDeriv_pow, Nat.descFactorial]⟩))
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (by simp)
  norm_num [readout, erased, realize, deriv_pow_field] at modified

def family : Registration arena.{uY, uJ} (type_of% (@common_shift_remainder.{uY, uJ})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@common_shift_remainder.{uY, uJ}, erased, erased_fails⟩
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
      (@common_shift_remainder.{uY, uJ}) (Realization signature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Experiment.RetardedTidalTaylor.common_shift_remainder.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Experiment.RetardedTidalTaylor.family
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
    owner := `D5.S3.ConceptDynamics.Experiment.RetardedTidalTaylor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ConceptDynamics.Experiment.RetardedTidalTaylor
