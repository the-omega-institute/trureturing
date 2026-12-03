import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.AdaptiveOffsetBudget

/-! Two exact transcript occurrences in the local ambiguity theorem. -/

noncomputable section
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport.AdaptiveOffsetBudget
open LeanInformationAudit

namespace Reg.D5.S3.Geometry.ProbabilityTransport.AdaptiveOffsetBudget

abbrev Parameters := Σ n : ℕ, Σ _ : ℝ → ℝ → Fin n → ℝ, Σ _ : List ℝ → ℝ,
  Σ _ : Fin n → ℝ, Σ _ : ℝ, Σ _ : Fin n → ℝ, ℝ

abbrev signature : Signature where
  Params := Parameters
  State _ := ℕ
  Role := Fin 2
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := List ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature := realize signature
  (fun i ⟨_, coefficient, step, p, x, q, y⟩ m =>
    if i = 0 then transcript coefficient step p x m else transcript coefficient step q y m)
  (fun e => nomatch e)

def rejected (i : Fin 2) : Realization signature := realize signature
  (fun j param m => if j = i then [0] else actual.readout j param m)
  (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (coefficient : ℝ → ℝ → Fin n → ℝ) (step : List ℝ → ℝ)
    (budget : ℕ), budget < n → ∀ (p : Fin n → ℝ), (∀ j, 0 < p j) → (∑ j, p j) = 1 →
    ∀ {b x ε : ℝ}, 0 < b → |x| ≤ b → 0 < ε →
    (budget + 1 = n → ∀ i < budget, ∀ j, ContinuousAt (fun y =>
      coefficient (step (transcript coefficient step p x i)) y j) x) →
    ∃ (q : Fin n → ℝ) (y : ℝ), (∑ j, q j) = 1 ∧
      |y| ≤ b ∧ |y - x| < ε ∧ (∀ j, 0 < q j ∧ |q j - p j| < ε) ∧
      (q ≠ p ∨ y ≠ x) ∧
      R.readout 0 ⟨n, coefficient, step, p, x, q, y⟩ budget =
        R.readout 1 ⟨n, coefficient, step, p, x, q, y⟩ budget

private theorem source_bridge : (type_of% @adaptive_transcript_collision) ↔ arena.Law actual :=
  Iff.rfl

private theorem rejected_law (i : Fin 2) : ¬ arena.Law (rejected i) := by
  intro h
  obtain ⟨q, y, _, _, _, _, _, heq⟩ := h (n := 1) (fun _ _ _ => 0) (fun _ => 0) 0
    (by decide) (fun _ => 1) (by simp) (by simp) (b := 1) (x := 0) (ε := 1)
    (by simp) (by simp) (by simp) (by simp)
  fin_cases i <;> simp [rejected, actual, realize, transcript] at heq

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, fun _ _ _ => 0, fun _ => 0, fun _ => 1, 0, fun _ => 1, 0⟩, 0, 1, ?_⟩
  fin_cases i <;> simp [actual, realize, transcript]

def source_registration : Registration arena (type_of% @adaptive_transcript_collision) where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@adaptive_transcript_collision), rejected 0, rejected_law 0⟩
  sensitivity := ⟨fun i => ⟨rejected i,
    fun j hj => by funext p m; simp [rejected, realize, hj], rfl, rejected_law i⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adaptive_transcript_collision) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.AdaptiveOffsetBudget.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.AdaptiveOffsetBudget.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun i ⟨_, coefficient, step, p, x, q, y⟩ m =>
      if i = 0 then transcript coefficient step p x m else transcript coefficient step q y m)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.AdaptiveOffsetBudget
    definition := none
    coordinates := #[0, 1, 2, 5, 9, 15, 16]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg",
          "arg", "arg", "arg", "arg", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["arg"]
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg",
          "arg", "arg", "arg", "arg", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["arg"]
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.ProbabilityTransport.AdaptiveOffsetBudget
