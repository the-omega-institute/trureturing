import D5.S3.Geometry.ProbabilityTransport.JointCappedAttainment
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum

/-! The mass inequality detects a change of budget even on the empty carrier. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedAttainment

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CostTransport.JointCappedAttainment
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
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K) (readout : ℝ → ℝ)
    (_ : ContinuousOn readout K) (cap : FiniteMeasure ℝ)
    (_ : ∀ᵐ t ∂(cap : Measure ℝ), t ∈ K) (rho : ℝ) (_ : 0 ≤ rho),
    ∃ p n : FiniteMeasure ℝ, (∀ᵐ t ∂(p : Measure ℝ), t ∈ K) ∧
      (n : Measure ℝ) ≤ (cap : Measure ℝ) ∧ p.mass = n.mass ∧ (p.mass : ℝ) ≤ O.readout () () rho / 2 ∧
      (∫ t : ℝ, t ∂(p : Measure ℝ)) = ∫ t : ℝ, t ∂(n : Measure ℝ) ∧
      ∀ p' n' : FiniteMeasure ℝ, (∀ᵐ t ∂(p' : Measure ℝ), t ∈ K) →
        (n' : Measure ℝ) ≤ (cap : Measure ℝ) → p'.mass = n'.mass → (p'.mass : ℝ) ≤ rho / 2 →
        (∫ t : ℝ, t ∂(p' : Measure ℝ)) = (∫ t : ℝ, t ∂(n' : Measure ℝ)) →
        (∫ t, readout t ∂(p' : Measure ℝ)) - (∫ t, readout t ∂(n' : Measure ℝ)) ≤
          (∫ t, readout t ∂(p : Measure ℝ)) - ∫ t, readout t ∂(n : Measure ℝ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨p, _, _, _, _, hBudget, _, _⟩ :=
    law (K := ∅) isCompact_empty (fun _ => 0) continuousOn_const 0 (by simp) 0 le_rfl
  change (p.mass : ℝ) ≤ (-2 : ℝ) / 2 at hBudget
  have hNonneg : 0 ≤ (p.mass : ℝ) := p.mass.coe_nonneg
  exact (not_le_of_gt (by norm_num : (-2 : ℝ) / 2 < 0)) (hNonneg.trans hBudget)

def family : Registration arena (type_of% @exists_maximizing_capped_pair) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_maximizing_capped_pair, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_maximizing_capped_pair) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedAttainment.exists_maximizing_capped_pair.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedAttainment.family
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
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedAttainment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "body", "arg", "arg", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedAttainment
