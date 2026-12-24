import D5.S3.Geometry.ProbabilityTransport.CarrierResidualRobustness
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The sharp competing-threshold bound uses the same budget as the signed errors. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CarrierResidualRobustness

open _root_.CostTransport.CarrierResidualRobustness
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := BudgetSignature
  Law O := ∀
      (Q : Measure ℝ) [IsFiniteMeasure Q] (g : ℝ → ℝ) (_hg : Integrable g Q)
      {c l q r ρ : ℝ} (_hc : 0 < c) (_hcl : c ≤ l) (_hQ : ∀ᵐ w ∂Q, c ≤ w)
      (_hq : q ∈ Icc l r) (_hρ : 0 ≤ ρ),
      (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, |e w / w| ∂Q) ≤ ρ →
        IsMinOn (correction Q (g + e)) (Icc l r) q) ↔
      ∀ t ∈ Icc l r, O.readout () () ρ * (essSup (fun w =>
        ENNReal.ofReal |max (w - t) 0 - max (w - q) 0|) Q).toReal ≤
        correction Q g t - correction Q g q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let Q : Measure ℝ := Measure.dirac 3
  have budgetLaw := law Q (0 : ℝ → ℝ) (by simp) (c := 1) (l := 1) (q := 1) (r := 2)
    (ρ := 1) zero_lt_one le_rfl (by norm_num [Q, ae_dirac_eq])
    (left_mem_Icc.mpr (by norm_num)) zero_le_one
  have hgap : ∀ t ∈ Icc (1 : ℝ) 2,
      rejected.readout () () 1 * (essSup (fun w =>
        ENNReal.ofReal |max (w - t) 0 - max (w - 1) 0|) Q).toReal ≤
        correction Q (0 : ℝ → ℝ) t - correction Q (0 : ℝ → ℝ) 1 := by
    intro t _
    simp [rejected, BudgetSignature, _root_.Reg.Support.SingleDependentReadout.signature,
      realize, correction]
  have failed := budgetLaw.mpr hgap (fun _ => 1) (integrable_const _)
    (by norm_num [Q, integral_dirac])
    (show (2 : ℝ) ∈ Icc 1 2 from right_mem_Icc.mpr (by norm_num))
  change correction Q ((0 : ℝ → ℝ) + fun _ => 1) 1 ≤
    correction Q ((0 : ℝ → ℝ) + fun _ => 1) 2 at failed
  norm_num [correction, Q, integral_dirac] at failed

def family : Registration arena (type_of% @stable_iff_essential_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stable_iff_essential_gap, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_iff_essential_gap) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.CarrierResidualRobustness.stable_iff_essential_gap.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.CarrierResidualRobustness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CarrierResidualRobustness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "body",
        "body", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CarrierResidualRobustness
