import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Source-bound table readouts for the exact adaptive recovery laws. -/

noncomputable section
open scoped Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport
open AdaptiveOffsetBudget (transcript)
open FiniteRateDelayStability (activation finiteMean pairedCommand)
open ThreeClockDelay (mean offsetBound)
open WindowAdaptiveBudget (exists_scan_identifies exists_three_clock_scan coeff paired_command_bounds)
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

namespace PairedCommands

abbrev Parameters := Σ n : ℕ, Σ _ : Fin n → ℝ, Σ _ : ℝ, Σ _ : Fin n, Σ _ : Fin 2, Fin n

abbrev signature : Signature where
  Params := Parameters
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ ⟨_, rate, b, i, k, j⟩ x =>
    coeff rate (pairedCommand rate b (i, k)) x j) (fun e => nomatch e)

def rejected : Realization signature := realize signature (fun _ _ _ => 3) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {rate : Fin n → ℝ} {b : ℝ},
    0 < b → (∀ j, 0 < rate j ∧ rate j ≤ 1) →
    (∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i) →
    (∀ i k x, |x| ≤ b → pairedCommand rate b (i, k) + x ≤ Real.log 3) →
    Function.Injective (pairedCommand rate b) ∧
    (∀ i k j x, |x| ≤ b →
      0 ≤ R.readout () ⟨n, rate, b, i, k, j⟩ x ∧
        R.readout () ⟨n, rate, b, i, k, j⟩ x ≤ 2) ∧
    (∀ i k j x y, |x| ≤ b → |y| ≤ b →
      |R.readout () ⟨n, rate, b, i, k, j⟩ x -
        R.readout () ⟨n, rate, b, i, k, j⟩ y| ≤ 2 * |x - y|)

private theorem bridge : (type_of% @paired_command_bounds) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hwindow (i : Fin 1) (k : Fin 2) (x : ℝ) (hx : |x| ≤ 1 / 1000) :
      pairedCommand (fun _ : Fin 1 => 1) (1 / 1000) (i, k) + x ≤ Real.log 3 := by
    have hk : (k.val : ℝ) ≤ 1 := by exact_mod_cast (show k.val ≤ 1 by omega)
    have hx' := (abs_le.mp hx).2
    simp only [pairedCommand, activation, div_one]
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  have hw := h (n := 1) (rate := fun _ => 1) (b := 1 / 1000) (by norm_num)
    (by intro j; norm_num) (by
      intro i j hij
      exfalso
      exact (Fin.fin_one_eq_zero i ▸ Fin.fin_one_eq_zero j ▸ hij).false) hwindow
  have hbad := (hw.2.1 0 0 0 0 (by norm_num)).2
  norm_num [rejected, realize] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, fun _ => 1, 1, 0, 0, 0⟩, 0, 1, ?_⟩
  intro he
  have hp : 0 < Real.log 2 / Real.sqrt 2 := FiniteRateDelayStability.gain_positive
  simp only [actual, realize, coeff, pairedCommand, activation, div_one, Fin.val_zero, Nat.cast_zero,
    zero_add, mul_one, add_zero] at he
  rw [show (Real.log 2 + 2 : ℝ) - Real.log 2 = 2 by ring,
    show (Real.log 2 + 2 + 1 : ℝ) - Real.log 2 = 3 by ring,
    max_eq_right (by norm_num : (0 : ℝ) ≤ 2), max_eq_right (by norm_num : (0 : ℝ) ≤ 3)] at he
  have hneq := Real.sinh_injective (mul_left_cancel₀ hp.ne' he)
  norm_num at hneq

def source : Registration arena (type_of% @paired_command_bounds) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@paired_command_bounds), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paired_command_bounds) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget.PairedCommands.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget.PairedCommands.source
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
    coordinates := #[0, 1, 2, 7, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn",
        "arg", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairedCommands

end Reg.D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget
