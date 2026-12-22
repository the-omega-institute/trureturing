import D5.S3.Geometry.ProbabilityTransport.JointCappedCompactDual
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum

/-! The primal feasible set detects an intervened budget on the empty carrier. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCompactDual

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CostTransport.JointCappedCompactDual
open LeanInformationAudit
open Set MeasureTheory
open scoped ENNReal NNReal

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ bound => bound) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => -2) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := BudgetSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K) (F : ℝ → ℝ) (_ : ContinuousOn F K)
    (cap : FiniteMeasure ℝ) (_ : ∀ᵐ t ∂(cap : Measure ℝ), t ∈ K)
    (rho : ℝ) (_ : 0 ≤ rho),
    ∃ v : ℝ, IsGreatest {y | ∃ p n : FiniteMeasure ℝ,
        Feasible K cap (O.readout () () rho) p n ∧ momentDefect p n = 0 ∧ readoutDifference F p n = y} v ∧
      IsGLB {u | ∃ b : ℝ, ∀ p n : FiniteMeasure ℝ,
        Feasible K cap rho p n → readoutDifference F p n - b * momentDefect p n ≤ u} v ∧
      ((∃ p n : FiniteMeasure ℝ, Feasible K cap rho p n ∧ 0 < momentDefect p n) →
        (∃ p n : FiniteMeasure ℝ, Feasible K cap rho p n ∧ momentDefect p n < 0) →
        ∃ b : ℝ, ∀ p n : FiniteMeasure ℝ,
          Feasible K cap rho p n → readoutDifference F p n - b * momentDefect p n ≤ v)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨v, hPrimal, _, _⟩ :=
    law (K := ∅) isCompact_empty (fun _ => 0) continuousOn_const 0 (by simp) 0 le_rfl
  obtain ⟨p, _, hFeasible, _, _⟩ := hPrimal.1
  have hBudget := hFeasible.2.2.2
  change (p.mass : ℝ) ≤ (-2 : ℝ) / 2 at hBudget
  have hNonneg : 0 ≤ (p.mass : ℝ) := p.mass.coe_nonneg
  exact (not_le_of_gt (by norm_num : (-2 : ℝ) / 2 < 0)) (hNonneg.trans hBudget)

def family : Registration arena (type_of% @exists_primal_compact_affine_dual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_primal_compact_affine_dual, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_primal_compact_affine_dual) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedCompactDual.exists_primal_compact_affine_dual.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCompactDual.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ bound => bound) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedCompactDual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "fn", "arg", "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace FeasibleImageCompact

private abbrev PairSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ × ℝ) (fun _ => ℝ × ℝ)

private def actual : Realization PairSignature :=
  realize PairSignature (fun _ _ z => z) (fun e => nomatch e)

private def rejected : Realization PairSignature :=
  realize PairSignature (fun _ _ z => (z.1, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := PairSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K) {F : ℝ → ℝ} (_ : ContinuousOn F K)
    {cap : FiniteMeasure ℝ} (_ : ∀ᵐ t ∂(cap : Measure ℝ), t ∈ K)
    {rho : ℝ},
    let A := {z : ℝ × ℝ | ∃ p n : FiniteMeasure ℝ, Feasible K cap rho p n ∧
      O.readout () () z = (momentDefect p n, readoutDifference F p n)}
    IsCompact A ∧ Convex ℝ A

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law (K := ∅) (F := fun _ => 0) (cap := 0) (rho := 0)
    isCompact_empty continuousOn_const (by simp [FiniteMeasure.toMeasure_zero])
  dsimp only at h
  have hc := h.1.image continuous_snd
  apply not_bddAbove_univ (α := ℝ)
  apply hc.bddAbove.mono
  intro y _
  have hy : Prod.snd ((0, y) : ℝ × ℝ) = y := rfl
  refine ⟨(0, y), ?_, hy⟩
  refine ⟨0, 0, ?_, ?_⟩
  · simp [Feasible, FiniteMeasure.toMeasure_zero]
  · simp [rejected, realize, momentDefect, readoutDifference]

def family : Registration arena (type_of% @feasible_image_compact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_image_compact, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨(), (0, 0), (0, 1), ?_⟩
    exact fun h => zero_ne_one (congrArg Prod.snd h)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@feasible_image_compact) (Realization PairSignature) Unit Unit where
  unitName := `CostTransport.JointCappedCompactDual.feasible_image_compact.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCompactDual.FeasibleImageCompact.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize PairSignature (fun _ _ z => z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedCompactDual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "value",
        "arg", "body", "arg", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FeasibleImageCompact

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCompactDual
