import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the normalized weighted cost in the first-order cap expansion. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit
  (outerHessian_at_gap outerQuadratic)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion

private abbrev signature : Signature := _root_.Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ × ℝ × ℝ × ℝ × (ℝ × ℝ)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ input => normalizeCost input.1 input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def relativeArena : Arena where
  signature := signature
  Law model :=
    let readCost := model.readout () ()
    ∀ {δ : ℝ}, 0 < δ →
      ∃ C ≥ 0, ∀ {α β γ c : ℝ}, 0 ≤ α → 0 ≤ β → 0 ≤ γ → c ∈ Icc 0 (1/2) →
        ∀ {z d : ℝ × ℝ}, z ∈ depthTriangle 1 → δ ≤ z.1 → euclideanSquare d = 1 →
        |lineHessian (fun x => readCost (α, β, γ, c, x)) z d -
          lineHessian (limitingCost α β γ) z d -
          c * (α+β) * lineHessian (fun x => 1 / (2 * x.1 * x.2)) z d| ≤
        C * ((α+β)*c^2 + β*c +
          (β+γ) * (c*z.2) * lineHessian (limitingCost 0 0 1) z d)

private theorem zero_rejected : ¬ relativeArena.Law zeroReadout := by
  intro h
  obtain ⟨C, _, hc⟩ := h (δ := 1/2) (by norm_num)
  have hCap : (0:ℝ) ∈ Icc 0 (1/2 : ℝ) := by constructor <;> norm_num
  have hDepth : ((1/2,1) : ℝ × ℝ) ∈ depthTriangle 1 := by
    change 0 < (1/2:ℝ) ∧ (1/2:ℝ) < 1 ∧ (1:ℝ) ≤ 1
    norm_num
  have hDir : euclideanSquare (1,0) = 1 := by norm_num [euclideanSquare]
  have hBound := hc (α := 0) (β := 0) (γ := 1) (by norm_num) (by norm_num) (by norm_num)
    hCap hDepth (by norm_num) hDir
  have hZero : lineHessian (fun _ : ℝ × ℝ => 0) ((1/2,1) : ℝ × ℝ) ((1,0) : ℝ × ℝ) = 0 := by
    norm_num [lineHessian, iteratedDeriv_const]
  simp only [zeroReadout, realize] at hBound
  rw [hZero, outerHessian_at_gap (by norm_num : (0:ℝ) < 1) (by norm_num : (1/2:ℝ) < 1)]
    at hBound
  norm_num [outerQuadratic] at hBound

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (0, 0, 1, 0, (1/4,1)), (0, 0, 1, 0, (1/2,1)), ?_⟩
  change normalizeCost 0 0 1 0 (1/4,1) ≠ normalizeCost 0 0 1 0 (1/2,1)
  norm_num [normalizeCost]

def weightedHessianCapFamily : Registration relativeArena
    (type_of% @weighted_cap_first_order) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_cap_first_order, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity relativeArena.Law actual
    zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def weightedHessianCapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_cap_first_order) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion.weighted_cap_first_order.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion.weightedHessianCapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨relativeArena⟩
  objectArena := .source ⟨relativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source relativeArena ⟨weightedHessianCapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion
