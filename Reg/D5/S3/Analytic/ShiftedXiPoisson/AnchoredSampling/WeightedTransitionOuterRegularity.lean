import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionOuterRegularity
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The sharp outer-depth regularity reads the original weighted scale-one inverse cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionOuterRegularity

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionOuterRegularity
  (weighted_outer_depth_sharp_regularity)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open WeightedTransitionQuadratic
  (interiorDesign interiorDesign_mem quadraticSignature quadraticActual quadraticZero
    quadratic_dependence)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability (triplePositiveFactor)
open Filter LeanInformationAudit Set
open scoped ContDiff Topology

private def outerRegularityArena : Arena where
  signature := quadraticSignature
  Law R := ∀ {α β : ℝ}, 0 < α → 0 < β → ∀ opt : ℝ → ℝ × ℝ,
    (∀ δ ≤ α, opt δ ∈ legalRatios ∧
      IsMinOn (fun p => R.readout () ⟨α, β, δ⟩ p) legalRatios (opt δ)) →
    let x := (opt 0).1
    let A := (α + β) * triplePositiveFactor 1 x - α / (4 * x)
    let C := (1 - x) / (4 * A + α * (2 - x))
    let V := fun δ => (opt δ).2
    ContDiffAt ℝ 1 V 0 ∧ HasDerivAt V 0 0 ∧
    HasDerivWithinAt (deriv V) 0 (Iio 0) 0 ∧
    HasDerivWithinAt (deriv V) (-2 * C ^ 2) (Ioi 0) 0 ∧
    ¬ DifferentiableAt ℝ (deriv V) 0

private theorem outerRegularity_zero_rejected : ¬ outerRegularityArena.Law quadraticZero := by
  intro h
  have result := h (α := 1) (β := 1) (by norm_num) (by norm_num) (fun _ => interiorDesign)
    (fun _ _ => ⟨interiorDesign_mem, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩)
  have hdiff : DifferentiableAt ℝ (deriv (fun _ : ℝ => interiorDesign.2)) 0 := by
    have hconst : deriv (fun _ : ℝ => interiorDesign.2) = fun _ => 0 := by
      funext δ
      exact deriv_const δ interiorDesign.2
    rw [hconst]
    exact differentiableAt_const 0
  exact result.2.2.2.2 hdiff

def outerRegularityFamily :
    Registration outerRegularityArena (type_of% @weighted_outer_depth_sharp_regularity) where
  actual := quadraticActual
  bridge := Iff.rfl
  variation := ⟨@weighted_outer_depth_sharp_regularity, quadraticZero,
    outerRegularity_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    outerRegularityArena.Law quadraticActual quadraticZero outerRegularity_zero_rejected
  dependence := quadratic_dependence

set_option linter.style.longLine false in
def outerRegularityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_outer_depth_sharp_regularity) (Realization quadraticSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionOuterRegularity.weighted_outer_depth_sharp_regularity.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionOuterRegularity.outerRegularityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨outerRegularityArena⟩
  objectArena := .source ⟨outerRegularityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source outerRegularityArena ⟨outerRegularityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quadraticSignature quadraticActual.readout quadraticActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionOuterRegularity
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionOuterRegularity
