import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAttainedValue
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The attained-value curvature reads the original weighted scale-one inverse cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAttainedValue

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAttainedValue
  (weighted_attained_value_curvature)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open WeightedTransitionQuadratic
  (interiorDesign interiorDesign_mem quadraticSignature quadraticActual quadraticZero
    quadratic_dependence)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
  (scaleOneInnerCost)
open Filter LeanInformationAudit Set
open scoped ContDiff Topology

private def attainedValueArena : Arena where
  signature := quadraticSignature
  Law R := ∀ {α β ε : ℝ}, 0 < α → 0 < β → 0 < ε → ∀ opt : ℝ → ℝ × ℝ,
    (∀ δ ∈ Ioo (-ε) ε, opt δ ∈ legalRatios ∧
      IsMinOn (fun p => R.readout () ⟨α, β, δ⟩ p) legalRatios (opt δ)) →
    let x := (opt 0).1
    let A := scaleOneInnerCost α β x
    let D := 4 * A + α * (2 - x)
    let H := deriv (deriv (fun y => R.readout () ⟨α, β, 0⟩ (y, 1))) x
    let left := -(9 / ((1 - x) ^ 4 * H))
    let right := left - (4 - x) / D
    let m := fun t => R.readout () ⟨α, β, t⟩ (opt t)
    ContDiffAt ℝ 1 m 0 ∧ HasDerivAt m (-(4 - x) / (1 - x)) 0 ∧
      HasDerivWithinAt (deriv m) left (Iio 0) 0 ∧
      HasDerivWithinAt (deriv m) right (Ioi 0) 0 ∧
      right < left ∧ left < 0 ∧ ¬ DifferentiableAt ℝ (deriv m) 0

private theorem attainedValue_zero_rejected : ¬ attainedValueArena.Law quadraticZero := by
  intro h
  have result := h (α := 1) (β := 1) (ε := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => interiorDesign)
    (fun _ _ => ⟨interiorDesign_mem, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩)
  have hdiff : DifferentiableAt ℝ (deriv (fun _ : ℝ => (0 : ℝ))) 0 := by
    simp
  exact result.2.2.2.2.2.2 hdiff

private theorem attainedValue_bridge :
    (type_of% @weighted_attained_value_curvature) ↔ attainedValueArena.Law quadraticActual := by
  simp only [attainedValueArena, quadraticActual, realize, sub_zero]

def attainedValueFamily :
    Registration attainedValueArena (type_of% @weighted_attained_value_curvature) where
  actual := quadraticActual
  bridge := attainedValue_bridge
  variation := ⟨attainedValue_bridge.mp (@weighted_attained_value_curvature), quadraticZero,
    attainedValue_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    attainedValueArena.Law quadraticActual quadraticZero attainedValue_zero_rejected
  dependence := quadratic_dependence

set_option linter.style.longLine false in
def attainedValueAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_attained_value_curvature) (Realization quadraticSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAttainedValue.weighted_attained_value_curvature.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAttainedValue.attainedValueFamily
  realizationSource := none
  generated := false
  arena := .source ⟨attainedValueArena⟩
  objectArena := .source ⟨attainedValueArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source attainedValueArena ⟨attainedValueFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quadraticSignature quadraticActual.readout quadraticActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAttainedValue
    definition := none
    coordinates := #[0, 1, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "body", "body",
        "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionAttainedValue
