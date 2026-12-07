import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Varying the offset in the table compatibility test. -/

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport
open ClockOffsetMidpoint ClockOffsetSeparation
open FiniteRateDelayStability (activation gain_positive pairedCommand)
open WindowAdaptiveBudget (coeff)
open LeanInformationAudit

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint

abbrev Parameters := Σ n : ℕ, Σ _ : Fin (n + 1) → ℝ, ℝ

abbrev signature : Signature where
  Params := Parameters
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Fin (p.1 + 1) → Fin 2 → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p u => firstColumns p.2.1 p.2.2 u) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ _ => endpointMidpoint p.2.1 p.2.2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (rate : Fin (n + 1) → ℝ) (b : ℝ),
    0 < b → 0 < rate 0 →
    (∀ j ≠ 0, 4 * b ≤ activation rate j - activation rate 0) →
    (∀ u, |u| ≤ b → ¬ Fits (R.readout () ⟨n, rate, b⟩ u) (endpointMidpoint rate b) 0 ∧
      ∃ w, Separates (firstColumns rate b u) (endpointMidpoint rate b) w 0) ∧
    (∀ w, ¬ Separates (firstColumns rate b (-b)) (endpointMidpoint rate b) w 0 ∨
      ¬ Separates (firstColumns rate b b) (endpointMidpoint rate b) w 0)

private theorem bridge : (type_of% @endpoint_midpoint_pointwise_only) ↔ arena.Law actual :=
  Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hgap (j : Fin 1) (hj : j ≠ 0) :
      4 * (1 : ℝ) ≤ activation (fun _ : Fin 1 => (1 : ℝ)) j -
        activation (fun _ : Fin 1 => (1 : ℝ)) 0 :=
    (hj (Fin.fin_one_eq_zero j)).elim
  have bad := (h (n := 0) (fun _ => 1) 1 zero_lt_one zero_lt_one hgap).1 0
    (by norm_num)
  apply bad.1
  refine ⟨fun _ => 1, fun _ => zero_le_one, by simp [Fin.sum_univ_one], fun i => ?_⟩
  simp [rejected, realize, weightedReadout, Fin.sum_univ_one]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨0, fun _ => 1, 1⟩, 0, 1, fun h => ?_⟩
  have hread := congrFun (congrFun h 0) 0
  change firstColumns (fun _ : Fin 1 => 1) 1 0 0 0 =
    firstColumns (fun _ : Fin 1 => 1) 1 1 0 0 at hread
  have ha (u : ℝ) (hu : 0 ≤ u) : firstColumns (fun _ : Fin 1 => 1) 1 u 0 0 =
      Real.log 2 / Real.sqrt 2 * Real.sinh (2 + u) := by
    simp only [firstColumns, pairedCommand, activation, coeff, div_one, Fin.val_zero,
      Nat.cast_zero, zero_add, mul_one]
    rw [show Real.log 2 + 2 + u - Real.log 2 = 2 + u by ring,
      max_eq_right (show 0 ≤ 2 + u by linarith)]
  rw [ha 0 le_rfl, ha 1 zero_le_one] at hread
  have heq := Real.sinh_injective (mul_left_cancel₀ gain_positive.ne' hread)
  linarith

def source : Registration arena (type_of% @endpoint_midpoint_pointwise_only) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@endpoint_midpoint_pointwise_only), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpoint_midpoint_pointwise_only) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint.source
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
    owner := `D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "fn", "arg", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint
