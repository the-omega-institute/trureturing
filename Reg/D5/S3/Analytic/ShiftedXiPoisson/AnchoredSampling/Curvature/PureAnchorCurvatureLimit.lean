import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration for the exact limiting curvature with only the anchor weight positive. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology LeanInformationAudit
open Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit (zero_modulus_max)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
  (depthTriangle depthTriangle_convex transformedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ × (ℝ × ℝ)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ input => transformedCost input.1 0 0 input.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def limitArena : Arena where
  signature := signature
  Law model :=
    let readCost := model.readout () ()
    ∀ {α : ℝ}, 0 < α →
    let L := 4 * α
    (Tendsto (fun c : ℝ => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
      (fun z => readCost (α, z) - m / 2 * (z.1 ^ 2 + z.2 ^ 2))}) (𝓝[>] 0) (𝓝 L)) ∧
    (∃ d : ℝ × ℝ, d.1 ^ 2 + d.2 ^ 2 = 1 ∧ lineHessian (limitingCost α 0 0) (1, 1) d = L) ∧
    (∀ (z d : ℝ × ℝ), 0 < z.1 → z.1 ≤ z.2 → z.2 ≤ 1 → d.1 ^ 2 + d.2 ^ 2 = 1 →
      L ≤ lineHessian (limitingCost α 0 0) z d) ∧
    ∀ (z d : ℝ × ℝ), 0 < z.1 → z.1 ≤ z.2 → z.2 ≤ 1 → d.1 ^ 2 + d.2 ^ 2 = 1 →
      z ≠ (1, 1) → L < lineHessian (limitingCost α 0 0) z d

private theorem limit_zero_rejected : ¬ limitArena.Law zeroReadout := by
  intro h
  obtain ⟨hLimit, _, _, _⟩ := h (α := 1) zero_lt_one
  have hPos : 0 < (4 : ℝ) * 1 := by norm_num
  simp only [zeroReadout, realize] at hLimit
  have hEq : (fun c : ℝ => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
      (fun z => 0 - m / 2 * (z.1 ^ 2 + z.2 ^ 2))}) =ᶠ[𝓝[>] 0] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with c hc
    rw [(zero_modulus_max hc).csSup_eq, mul_zero]
  exact hPos.ne' (tendsto_nhds_unique (hLimit.congr' hEq) tendsto_const_nhds)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (1, (1 / 4, 1 / 2)), (1, (1 / 3, 1 / 2)), ?_⟩
  change transformedCost 1 0 0 (1 / 4, 1 / 2) ≠ transformedCost 1 0 0 (1 / 3, 1 / 2)
  norm_num [transformedCost]

def pureAnchorFamily : Registration limitArena (type_of% @pure_anchor_curvature_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pure_anchor_curvature_limit, zeroReadout, limit_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity limitArena.Law actual
    zeroReadout limit_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def pureAnchorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pure_anchor_curvature_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit.pure_anchor_curvature_limit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit.pureAnchorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨pureAnchorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
