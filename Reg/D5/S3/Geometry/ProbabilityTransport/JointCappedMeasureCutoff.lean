import D5.S3.Geometry.ProbabilityTransport.JointCappedMeasureCutoff
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum

/-! The fixed-slope feasible set detects an intervention on the common mass budget. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedMeasureCutoff

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CostTransport.JointCappedMeasureCutoff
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
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K) (_ : K.Nonempty)
    (F : ℝ → ℝ) (_ : ContinuousOn F K) (C : FiniteMeasure ℝ)
    (_ : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K) (rho : ℝ) (_ : 0 ≤ rho) (b : ℝ),
    let G := fun t : ℝ => F t - b * t
    ∃ top ∈ K, IsMaxOn G K top ∧
      ∃ τ, 0 ≤ τ ∧
        (C : Measure ℝ).real {t | τ < G top - G t} ≤ rho / 2 ∧
        (τ = 0 ∨ rho / 2 ≤ (C : Measure ℝ).real {t | τ ≤ G top - G t}) ∧
        IsGreatest {v | ∃ p n : FiniteMeasure ℝ, Feasible K C (O.readout () () rho) p n ∧
          readoutDifference F p n - b * momentDefect p n = v}
          ((rho / 2) * τ + ∫ t, max (G top - G t - τ) 0 ∂(C : Measure ℝ)) ∧
        ∀ σ, 0 ≤ σ →
          (rho / 2) * τ + (∫ t, max (G top - G t - τ) 0 ∂(C : Measure ℝ)) ≤
            (rho / 2) * σ + ∫ t, max (G top - G t - σ) 0 ∂(C : Measure ℝ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, _, _, _, _, hMax, _⟩ :=
    law (K := {(0 : ℝ)}) isCompact_singleton (singleton_nonempty 0)
      (fun _ => 0) continuousOn_const 0 (by simp) 0 le_rfl 0
  obtain ⟨p, _, hFeasible, _⟩ := hMax.1
  have hBudget := hFeasible.2.2.2
  change (p.mass : ℝ) ≤ (-2 : ℝ) / 2 at hBudget
  exact (not_le_of_gt (by norm_num : (-2 : ℝ) / 2 < 0))
    (p.mass.coe_nonneg.trans hBudget)

def family : Registration arena (type_of% @exists_fixed_slope_cutoff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_fixed_slope_cutoff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_fixed_slope_cutoff) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedMeasureCutoff.exists_fixed_slope_cutoff.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedMeasureCutoff.family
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
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedMeasureCutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "arg",
  "arg", "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "arg", "body", "arg", "body", "arg", "body", "fn",
  "arg", "fn", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedMeasureCutoff
