import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget

/-! Source-bound table readouts for the exact adaptive recovery laws. -/

noncomputable section
open scoped Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport
open AdaptiveOffsetBudget (transcript)
open FiniteRateDelayStability (activation finiteMean pairedCommand)
open ThreeClockDelay (mean offsetBound)
open WindowAdaptiveBudget (exists_scan_identifies exists_three_clock_scan)
open LeanInformationAudit

namespace Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget

namespace FiniteRates

abbrev Parameters := Σ n : ℕ, Σ _ : ℝ → ℝ → Fin (n + 1) → ℝ, Σ _ : ℝ, ℝ

abbrev signature : Signature where
  Params := Parameters
  State param := Fin (param.1 + 1) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ param p => param.2.1 param.2.2.1 param.2.2.2 ⬝ᵥ p) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (rate : Fin (n + 1) → ℝ) (b : ℝ),
    0 < b → (∀ j, 0 < rate j) → (∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i) →
    ∃ (coefficient : ℝ → ℝ → Fin (n + 1) → ℝ) (step : List ℝ → ℝ),
      (∀ t x p, R.readout () ⟨n, coefficient, t, x⟩ p = finiteMean rate p x t) ∧
      (∀ history, ∃ i : Fin (n + 1) × Fin 2, step history = pairedCommand rate b i) ∧
      ∀ (p q : Fin (n + 1) → ℝ) (x y : ℝ), (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) →
        (∑ j, p j) = 1 → (∑ j, q j) = 1 → |x| ≤ b → |y| ≤ b →
        transcript coefficient step p x (n + 1) = transcript coefficient step q y (n + 1) →
        p = q ∧ x = y

private theorem bridge : (type_of% @exists_scan_identifies) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨coefficient, step, hre, _⟩ := h (n := 0) (fun _ => 1) 1
    (by norm_num) (by intros; norm_num) (by
      intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      change i.val < j.val at hij
      omega)
  have bad := hre 0 0 (fun _ => 0)
  simp [rejected, realize, finiteMean] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨0, fun _ _ _ => 1, 0, 0⟩, fun _ => 0, fun _ => 1, ?_⟩
  simp [actual, realize, dotProduct]

def source : Registration arena (type_of% @exists_scan_identifies) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@exists_scan_identifies), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_scan_identifies) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget.FiniteRates.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget.FiniteRates.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget
    definition := none
    coordinates := #[0, 6, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteRates

namespace ThreeClocks

abbrev Parameters := Σ _ : ℝ → ℝ → Fin 64 → ℝ, Σ _ : ℝ, ℝ

abbrev signature : Signature where
  Params := Parameters
  State _ := Fin 64 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ param p => param.1 param.2.1 param.2.2 ⬝ᵥ p) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∃ (coefficient : ℝ → ℝ → Fin 64 → ℝ) (step : List ℝ → ℝ),
    (∀ t x p, R.readout () ⟨coefficient, t, x⟩ p = mean p x t) ∧
    (∀ history x, |x| ≤ offsetBound →
      Real.log 2 < step history + x ∧ step history + x < Real.log 3) ∧
    ∀ (p q : Fin 64 → ℝ) (x y : ℝ), (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) →
      (∑ j, p j) = 1 → (∑ j, q j) = 1 → |x| ≤ offsetBound → |y| ≤ offsetBound →
      transcript coefficient step p x 64 = transcript coefficient step q y 64 →
      p = q ∧ x = y

private theorem bridge : (type_of% @exists_three_clock_scan) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨coefficient, step, hre, _⟩ := h
  have bad := hre 0 0 (fun _ => 0)
  simp [rejected, realize, mean, dotProduct] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨fun _ _ _ => 1, 0, 0⟩, fun _ => 0, fun _ => 1, ?_⟩
  norm_num [actual, realize, dotProduct]

def source : Registration arena (type_of% @exists_three_clock_scan) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@exists_three_clock_scan), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_three_clock_scan) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget.ThreeClocks.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget.ThreeClocks.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThreeClocks

end Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget
