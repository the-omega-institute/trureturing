import D5.S3.QuantumBounds.FubiniStudyRecordFeasibility
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuantumBounds.FubiniStudyRecordFeasibility

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuantumBounds.FubiniStudyRecordFeasibility

noncomputable section

universe u v

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ γ => 1 - γ) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  cases role
  change (1 : ℝ) - 0 ≠ 1 - 1
  norm_num

private abbrev weightedArena : Arena where
  signature := signature
  Law R := ∀ {ι : Type u} {E : Type v} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (γ : ℝ) (c w : ι → ℝ) (a : E) (records : ι → E),
    ‖a‖ = 1 → (∀ i, ‖records i‖ = 1) → (∀ i, 0 ≤ c i) →
    (∀ i, c i ≤ ‖inner ℂ a (records i)‖) → (∀ i, 0 ≤ w i) →
    (∀ i j, i ≠ j → ‖inner ℂ (records i) (records j)‖ ≤ γ) →
    (∑ i, c i * w i) ^ 2 ≤ R.readout () () γ * (∑ i, w i ^ 2) + γ * (∑ i, w i) ^ 2

private theorem weighted_rejected : ¬ weightedArena.{u, v}.Law rejected := by
  intro h
  let a : EuclideanSpace ℂ (ULift.{v} (Fin 1)) := EuclideanSpace.single ⟨0⟩ 1
  have ha : ‖a‖ = 1 := by simp [a, PiLp.norm_single]
  let c : ULift.{u} (Fin 1) → ℝ := fun _ => 0
  let w : ULift.{u} (Fin 1) → ℝ := fun _ => 1
  have hbad := h 0 c w a (fun _ => a) ha (fun _ => ha) (fun _ => le_rfl)
    (fun _ => norm_nonneg _) (fun _ => zero_le_one)
    (fun i j hne => (hne (Subsingleton.elim i j)).elim)
  change (∑ i, c i * w i) ^ 2 ≤ (-1 : ℝ) * (∑ i, w i ^ 2) + 0 * (∑ i, w i) ^ 2 at hbad
  norm_num [c, w] at hbad

def weightedEvidence : Registration weightedArena.{u, v}
    (type_of% @weighted_record_overlap_bound.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_record_overlap_bound.{u, v}, rejected, weighted_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity weightedArena.{u, v}.Law
    actual rejected weighted_rejected
  dependence := dependence

/-- The diagonal correction in the quadratic weight bound. -/
def weightedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_record_overlap_bound.{u, v}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.FubiniStudyRecordFeasibility.weightedUnit
  realizationName := `Reg.D5.S3.QuantumBounds.FubiniStudyRecordFeasibility.weightedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨weightedArena.{u, v}⟩
  objectArena := .source ⟨weightedArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source weightedArena.{u, v} ⟨weightedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ γ => 1 - γ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.FubiniStudyRecordFeasibility
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev cutoffArena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (γ : ℝ) (c : Fin n → ℝ), 0 ≤ γ → γ < 1 →
    (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) →
    ∃! t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
      R.readout () () γ * t = γ * ∑ i, max (c i - t) 0 ∧
      ((∑ i, c i * (max (c i - t) 0 / (1 - γ))) ≤ 1 ↔
        ∃ (a : EuclideanSpace ℂ (Fin (max 1 n)))
          (records : Fin n → EuclideanSpace ℂ (Fin (max 1 n))),
          ‖a‖ = 1 ∧ (∀ i, ‖records i‖ = 1) ∧
          (∀ i, c i ≤ ‖inner ℂ a (records i)‖) ∧
          ∀ i j, i ≠ j → ‖inner ℂ (records i) (records j)‖ ≤ γ)

private theorem cutoff_rejected : ¬ cutoffArena.Law rejected := by
  intro h
  obtain ⟨t, ht, _⟩ :=
    h (n := 1) (1 / 2) (fun _ => 1) (by norm_num) (by norm_num)
      (fun _ => ⟨zero_le_one, le_rfl⟩)
  have heq := ht.2.1
  change (-1 : ℝ) * t = 1 / 2 * ∑ _i : Fin 1, max (1 - t) 0 at heq
  rw [Fin.sum_univ_one] at heq
  linarith [ht.1.1, le_max_left (1 - t) 0]

def cutoffEvidence : Registration cutoffArena (type_of% @record_overlap_feasibility) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@record_overlap_feasibility, rejected, cutoff_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity cutoffArena.Law
    actual rejected cutoff_rejected
  dependence := dependence

/-- The correction multiplying the cutoff in its defining equation. -/
def cutoffRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@record_overlap_feasibility) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.QuantumBounds.FubiniStudyRecordFeasibility.cutoffUnit
  realizationName := `Reg.D5.S3.QuantumBounds.FubiniStudyRecordFeasibility.cutoffEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cutoffArena⟩
  objectArena := .source ⟨cutoffArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cutoffArena ⟨cutoffEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ γ => 1 - γ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.FubiniStudyRecordFeasibility
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuantumBounds.FubiniStudyRecordFeasibility
