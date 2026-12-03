import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.ClockMidpointTolerance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Source-bound variation of the first coordinate in the matched-sum criterion. -/

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport
open ClockMidpointTolerance ClockOffsetMidpoint ClockOffsetSeparation
open FiniteRateDelayStability (activation gain_positive pairedCommand)
open WindowAdaptiveBudget (coeff)
open LeanInformationAudit Set

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ClockMidpointTolerance

abbrev Parameters := Σ n : ℕ, Σ _ : Fin (n + 1) → ℝ, ℝ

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
  realize signature (fun _ p u => firstColumns p.2.1 p.2.2 u 0 0) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p u =>
    endpointMidpoint p.2.1 p.2.2 0 + endpointMidpoint p.2.1 p.2.2 1 -
      firstColumns p.2.1 p.2.2 u 0 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (rate : Fin (n + 1) → ℝ) (b : ℝ),
    0 < b → 0 < rate 0 → (∀ j ≠ 0, 4 * b ≤ activation rate j - activation rate 0) →
    let a := firstColumns rate b
    let r := endpointMidpoint rate b
    ∃ uStar ∈ Ioo 0 b,
      (∀ u, |u| ≤ b → (R.readout () ⟨n, rate, b⟩ u + a u 0 1 = r 0 + r 1 ↔ u = uStar)) ∧
      let ε := r 1 - a uStar 0 1
      0 < ε ∧
      (∀ u, |u| ≤ b → ∀ p : Fin (n + 1) → ℝ,
        (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
        ((∀ k, |weightedReadout (a u) p k - r k| ≤ ε) ↔ u = uStar ∧ p 0 = 1)) ∧
      (∀ τ : ℝ, (∃ u, |u| ≤ b ∧ Fits (a u) r τ) ↔ ε ≤ τ) ∧
      ∃ wL wR : Fin 2 → ℝ,
        wL 0 < 0 ∧ 0 < wL 1 ∧ wR 0 < 0 ∧ 0 < wR 1 ∧
        ∀ τ ∈ Ico 0 ε,
          (∀ u ∈ Icc (-b) uStar, Separates (a u) r wL τ) ∧
          (∀ u ∈ Icc uStar b, Separates (a u) r wR τ)

private theorem bridge : (type_of% @endpoint_midpoint_sharp_tolerance) ↔ arena.Law actual :=
  Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hgap (j : Fin 1) (hj : j ≠ 0) :
      4 * (1 : ℝ) ≤ activation (fun _ : Fin 1 => (1 : ℝ)) j -
        activation (fun _ : Fin 1 => (1 : ℝ)) 0 :=
    (hj (Fin.fin_one_eq_zero j)).elim
  obtain ⟨uStar, huStar, hmatch, _⟩ :=
    h (n := 0) (fun _ => 1) 1 zero_lt_one zero_lt_one hgap
  have hzero := (hmatch 0 (by norm_num)).mp (by simp [rejected, realize])
  exact huStar.1.ne hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨0, fun _ => 1, 1⟩, 0, 1, fun h => ?_⟩
  change firstColumns (fun _ : Fin 1 => 1) 1 0 0 0 =
    firstColumns (fun _ : Fin 1 => 1) 1 1 0 0 at h
  have ha (u : ℝ) (hu : 0 ≤ u) : firstColumns (fun _ : Fin 1 => 1) 1 u 0 0 =
      Real.log 2 / Real.sqrt 2 * Real.sinh (2 + u) := by
    simp only [firstColumns, pairedCommand, activation, coeff, div_one, Fin.val_zero,
      Nat.cast_zero, zero_add, mul_one]
    rw [show Real.log 2 + 2 + u - Real.log 2 = 2 + u by ring,
      max_eq_right (show 0 ≤ 2 + u by linarith)]
  rw [ha 0 le_rfl, ha 1 zero_le_one] at h
  have heq := Real.sinh_injective (mul_left_cancel₀ gain_positive.ne' h)
  linarith

def source : Registration arena (type_of% @endpoint_midpoint_sharp_tolerance) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@endpoint_midpoint_sharp_tolerance), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpoint_midpoint_sharp_tolerance) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockMidpointTolerance.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockMidpointTolerance.source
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
    owner := `D5.S3.Geometry.ProbabilityTransport.ClockMidpointTolerance
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "body", "body", "fn", "arg", "fn", "arg",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.ProbabilityTransport.ClockMidpointTolerance
