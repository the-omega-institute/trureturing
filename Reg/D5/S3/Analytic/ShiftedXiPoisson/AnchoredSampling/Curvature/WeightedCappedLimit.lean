import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration for the limiting optimal curvature of capped weighted sampling. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
  (depthTriangle depthTriangle_convex transformedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ
    (fun _ => ℝ × (ℝ × (ℝ × ℝ))) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ α input => transformedCost α input.1 input.2.1 input.2.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def limitArena : Arena where
  signature := signature
  Law model :=
    ∀ {α : ℝ},
    let readCost := model.readout () α
    ∀ {β γ : ℝ}, 0 ≤ α → 0 < β → 0 ≤ γ →
      ∃ L > 0,
        IsLeast ((fun p => lineHessian (limitingCost α β γ) p.1 p.2) '' capEdgeUnitDirections) L ∧
        (∀ p ∈ cappedUnitDirections, p.1.2 < 1 →
          L < lineHessian (limitingCost α β γ) p.1 p.2) ∧
        Tendsto (fun c => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
          (fun z => readCost (β, γ, z) - m / 2 * (z.1 ^ 2 + z.2 ^ 2))}) (𝓝[>] 0) (𝓝 L)

private theorem zero_modulus_max {c : ℝ} (hc : 0 < c) :
    IsGreatest {m | ConvexOn ℝ (depthTriangle c)
      (fun z => 0 - m / 2 * (z.1 ^ 2 + z.2 ^ 2))} 0 := by
  constructor
  · change ConvexOn ℝ (depthTriangle c) (fun z => 0 - 0 / 2 * (z.1 ^ 2 + z.2 ^ 2))
    simpa using convexOn_const (0 : ℝ) (depthTriangle_convex c)
  · intro m hm
    let x : ℝ × ℝ := (c / 4, c)
    let y : ℝ × ℝ := (c / 2, c)
    have hx : x ∈ depthTriangle c := ⟨by dsimp [x]; positivity, by dsimp [x]; linarith, le_rfl⟩
    have hy : y ∈ depthTriangle c := ⟨by dsimp [y]; positivity, by dsimp [y]; linarith, le_rfl⟩
    have hMid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (3 * c / 8, c) := by
      apply Prod.ext <;> simp [x, y, Prod.smul_mk, smul_eq_mul] <;> ring
    have hJ := hm.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [hMid] at hJ
    simp only [x, y, smul_eq_mul] at hJ
    have hprod : m * c ^ 2 ≤ 0 := by nlinarith only [hJ]
    exact nonpos_of_mul_nonpos_left hprod (sq_pos_of_pos hc)

private theorem limit_zero_rejected : ¬ limitArena.Law zeroReadout := by
  intro h
  obtain ⟨L, hL, _, _, hLimit⟩ := h (α := 1) (β := 1) (γ := 0) (by norm_num) (by norm_num) le_rfl
  simp only [zeroReadout, realize] at hLimit
  have hEq : (fun c : ℝ => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
      (fun z => 0 - m / 2 * (z.1 ^ 2 + z.2 ^ 2))}) =ᶠ[𝓝[>] 0] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with c hc
    rw [(zero_modulus_max hc).csSup_eq, mul_zero]
  exact hL.ne' (tendsto_nhds_unique (hLimit.congr' hEq) tendsto_const_nhds)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, (1, 0, (1 / 4, 1 / 2)), (1, 0, (1 / 3, 1 / 2)), ?_⟩
  change transformedCost 1 1 0 (1 / 4, 1 / 2) ≠ transformedCost 1 1 0 (1 / 3, 1 / 2)
  norm_num [transformedCost]

def cappedLimitFamily : Registration limitArena (type_of% @weighted_capped_curvature_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_capped_curvature_limit, zeroReadout, limit_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity limitArena.Law actual
    zeroReadout limit_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def cappedLimitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_capped_curvature_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit.weighted_capped_curvature_limit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit.cappedLimitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨cappedLimitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
