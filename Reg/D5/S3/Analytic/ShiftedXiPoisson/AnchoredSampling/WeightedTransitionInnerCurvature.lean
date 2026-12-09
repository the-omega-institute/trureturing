import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerCurvature
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The inner-depth curvature jump reads the original weighted scale-one inverse cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerCurvature

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerCurvature
  (weighted_inner_depth_curvature_jump)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open WeightedTransitionQuadratic
  (interiorDesign interiorDesign_mem quadraticSignature quadraticActual quadraticZero
    quadratic_dependence)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
  (scaleOneInnerCost)
open Filter LeanInformationAudit Set
open scoped ContDiff Topology

private def innerCurvatureArena : Arena where
  signature := quadraticSignature
  Law R := ∀ {α β ε : ℝ}, 0 < α → 0 < β → 0 < ε → ∀ opt : ℝ → ℝ × ℝ,
    (∀ δ ∈ Ioo (-ε) ε, opt δ ∈ legalRatios ∧
      IsMinOn (fun p => R.readout () ⟨α, β, δ⟩ p) legalRatios (opt δ)) →
    let x := (opt 0).1
    let A := scaleOneInnerCost α β x
    let C := (1 - x) / (4 * A + α * (2 - x))
    let inner := fun δ => (opt δ).1
    ∃ L R : ℝ,
      HasDerivWithinAt (deriv inner) L (Iio 0) 0 ∧
      HasDerivWithinAt (deriv inner) R (Ioi 0) 0 ∧
      R - L = C * deriv inner 0 ∧ L < R ∧ ¬ DifferentiableAt ℝ (deriv inner) 0

private theorem innerCurvature_zero_rejected : ¬ innerCurvatureArena.Law quadraticZero := by
  intro h
  have result := h (α := 1) (β := 1) (ε := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => interiorDesign)
    (fun _ _ => ⟨interiorDesign_mem, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩)
  obtain ⟨_, _, _, _, _, _, hnot⟩ := result
  have hdiff : DifferentiableAt ℝ (deriv (fun _ : ℝ => interiorDesign.1)) 0 := by
    have hconst : deriv (fun _ : ℝ => interiorDesign.1) = fun _ => 0 := by
      funext δ
      exact deriv_const δ interiorDesign.1
    rw [hconst]
    exact differentiableAt_const 0
  exact hnot hdiff

def innerCurvatureFamily :
    Registration innerCurvatureArena (type_of% @weighted_inner_depth_curvature_jump) where
  actual := quadraticActual
  bridge := Iff.rfl
  variation := ⟨@weighted_inner_depth_curvature_jump, quadraticZero,
    innerCurvature_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    innerCurvatureArena.Law quadraticActual quadraticZero innerCurvature_zero_rejected
  dependence := quadratic_dependence

set_option linter.style.longLine false in
def innerCurvatureAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_inner_depth_curvature_jump) (Realization quadraticSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerCurvature.weighted_inner_depth_curvature_jump.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerCurvature.innerCurvatureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨innerCurvatureArena⟩
  objectArena := .source ⟨innerCurvatureArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source innerCurvatureArena ⟨innerCurvatureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quadraticSignature quadraticActual.readout quadraticActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerCurvature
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerCurvature
