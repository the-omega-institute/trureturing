import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerThreshold
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The inner-depth threshold slope reads the original weighted scale-one inverse cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerThreshold

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerThreshold
  (weighted_inner_threshold_contDiff)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open WeightedTransitionQuadratic
  (interiorDesign interiorDesign_mem quadraticSignature quadraticActual quadraticZero
    quadratic_dependence)
open Filter LeanInformationAudit Set
open scoped ContDiff Topology

private def innerThresholdArena : Arena where
  signature := quadraticSignature
  Law R := ∀ {α β : ℝ}, 0 < α → 0 < β → ∀ opt : ℝ → ℝ × ℝ,
    (∀ δ ≤ α, opt δ ∈ legalRatios ∧
      IsMinOn (fun p => R.readout () ⟨α, β, δ⟩ p) legalRatios (opt δ)) →
    let x := (opt 0).1
    let H := deriv (deriv (fun y => R.readout () ⟨α, β, 0⟩ (y, 1))) x
    let inner := fun δ => (opt δ).1
    ContDiffAt ℝ 1 inner 0 ∧ HasDerivAt inner (3 / (1 - x) ^ 2 / H) 0 ∧
      0 < deriv inner 0

private theorem innerThreshold_zero_rejected : ¬ innerThresholdArena.Law quadraticZero := by
  intro h
  have result := h (α := 1) (β := 1) (by norm_num) (by norm_num) (fun _ => interiorDesign)
    (fun _ _ => ⟨interiorDesign_mem, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩)
  have hpositive := result.2.2
  change 0 < deriv (fun _ : ℝ => interiorDesign.1) 0 at hpositive
  simpa only [deriv_const, lt_self_iff_false] using hpositive

def innerThresholdFamily :
    Registration innerThresholdArena (type_of% @weighted_inner_threshold_contDiff) where
  actual := quadraticActual
  bridge := by
    simp only [innerThresholdArena, quadraticActual, realize, sub_zero]
  variation := ⟨by
    simpa only [innerThresholdArena, quadraticActual, realize, sub_zero]
      using @weighted_inner_threshold_contDiff, quadraticZero, innerThreshold_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    innerThresholdArena.Law quadraticActual quadraticZero innerThreshold_zero_rejected
  dependence := quadratic_dependence

set_option linter.style.longLine false in
def innerThresholdAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_inner_threshold_contDiff) (Realization quadraticSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerThreshold.weighted_inner_threshold_contDiff.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerThreshold.innerThresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨innerThresholdArena⟩
  objectArena := .source ⟨innerThresholdArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source innerThresholdArena ⟨innerThresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quadraticSignature quadraticActual.readout quadraticActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerThreshold
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "body",
        "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerThreshold
