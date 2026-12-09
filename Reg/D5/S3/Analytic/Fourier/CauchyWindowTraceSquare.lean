import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyWindowTraceSquare
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Analytic.Fourier.CauchyWindowTraceSquare

open _root_.D5.S3.Analytic.Fourier.CauchyWindowOperator
open _root_.D5.S3.Analytic.Fourier.CauchyWindowTraceSquare
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit MeasureTheory Set

noncomputable section

abbrev signature : Signature where
  Params := ℝ
  State _ := ℝ × ℝ → ℝ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ A f => ∫ p, f p ∂((physicalMeasure A).prod (physicalMeasure A)))
    (fun e => nomatch e)

private def rejected (role : Bool) : Realization signature :=
  realize signature (fun i A f =>
    (∫ p, f p ∂((physicalMeasure A).prod (physicalMeasure A))) + if i = role then 1 else 0)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law V := ∀ {A : ℝ}, 0 < A →
    V.readout false A (fun p => (1 + ((p.1 - p.2) / 2) ^ 2)⁻¹) =
      2 * Real.arctan A / A - Real.log (1 + A ^ 2) / A ^ 2 ∧
    V.readout true A (fun p => ‖(1 - Complex.I * (((p.1 - p.2) / 2 : ℝ) : ℂ))⁻¹‖ ^ 2) =
      2 * Real.arctan A / A - Real.log (1 + A ^ 2) / A ^ 2

private theorem rejected_law (role : Bool) : ¬ arena.Law (rejected role) := by
  intro h
  have he := physical_window_kernel_sq_integral (A := 1) zero_lt_one
  have hb := h (A := 1) zero_lt_one
  cases role
  · have hbad := hb.1
    change (∫ p : ℝ × ℝ, (1 + ((p.1 - p.2) / 2) ^ 2)⁻¹
      ∂((physicalMeasure 1).prod (physicalMeasure 1))) + 1 = _ at hbad
    linarith [he.1]
  · have hbad := hb.2
    change (∫ p : ℝ × ℝ, ‖(1 - Complex.I * (((p.1 - p.2) / 2 : ℝ) : ℂ))⁻¹‖ ^ 2
      ∂((physicalMeasure 1).prod (physicalMeasure 1))) + 1 = _ at hbad
    linarith [he.2]

private theorem actual_sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨rejected i, ?_, rfl, rejected_law i⟩
    intro j hj
    funext A f
    simp [actual, rejected, realize, hj]
  · intro e
    exact nomatch e

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1, fun _ => 0, fun _ => 1, ?_⟩
  change (∫ _ : ℝ × ℝ, (0 : ℝ) ∂((physicalMeasure 1).prod (physicalMeasure 1))) ≠
    ∫ _ : ℝ × ℝ, (1 : ℝ) ∂((physicalMeasure 1).prod (physicalMeasure 1))
  have hm : physicalMeasure 1 univ = 1 := by
    norm_num [physicalMeasure, Measure.smul_apply, Real.volume_Icc]
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  letI : IsFiniteMeasure (physicalMeasure 1) := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  rw [integral_zero, integral_const, measureReal_def, ← univ_prod_univ, Measure.prod_prod, hm]
  simp

def family : Registration arena (type_of% @physical_window_kernel_sq_integral) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_window_kernel_sq_integral, rejected false, rejected_law false⟩
  sensitivity := actual_sensitivity
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_window_kernel_sq_integral) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Fourier.CauchyWindowTraceSquare.unit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyWindowTraceSquare.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ A f => ∫ p, f p ∂((physicalMeasure A).prod (physicalMeasure A)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyWindowTraceSquare
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }, {
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Fourier.CauchyWindowTraceSquare
