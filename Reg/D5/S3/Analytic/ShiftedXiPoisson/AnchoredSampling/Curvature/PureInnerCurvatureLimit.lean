import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureInnerCurvatureLimit
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration for the exact limiting curvature with only the inner weight positive. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
  (depthTriangle depthTriangle_convex transformedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureInnerCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureInnerCurvatureLimit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ × (ℝ × ℝ)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ input => transformedCost 0 input.1 0 input.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def limitArena : Arena where
  signature := signature
  Law model :=
    let readCost := model.readout () ()
    ∀ {β : ℝ}, 0 < β →
    ∃ r : ℝ, 2 < r ∧ stationaryPolynomial r = 0 ∧
      (∀ s > 2, stationaryPolynomial s = 0 → s = r) ∧
      let L := β * (8 * (1 + r) ^ 5 * (2 * r - 3) / (r ^ 2 * ((3 * r - 4) * (2 * r ^ 2 + 3))))
      IsLeast ((fun p => lineHessian (limitingCost 0 β 0) p.1 p.2) '' cappedUnitDirections) L ∧
      (∀ p ∈ cappedUnitDirections, lineHessian (limitingCost 0 β 0) p.1 p.2 = L →
        p.1 = (r / (1 + r), 1)) ∧
      Tendsto (fun c : ℝ => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
        (fun z => readCost (β, z) - m / 2 * (z.1 ^ 2 + z.2 ^ 2))}) (𝓝[>] 0) (𝓝 L)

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
  obtain ⟨r, hr, _, _, _, _, hLimit⟩ := h (β := 1) zero_lt_one
  have hPos : 0 < (1 : ℝ) * (8 * (1 + r) ^ 5 * (2 * r - 3) /
      (r ^ 2 * ((3 * r - 4) * (2 * r ^ 2 + 3)))) := by
    have hr₀ : 0 < r := zero_lt_two.trans hr
    have h₁ : 0 < 2 * r - 3 := by linarith
    have h₂ : 0 < 3 * r - 4 := by linarith
    positivity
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
  change transformedCost 0 1 0 (1 / 4, 1 / 2) ≠ transformedCost 0 1 0 (1 / 3, 1 / 2)
  norm_num [transformedCost]

def pureInnerFamily : Registration limitArena (type_of% @pure_inner_curvature_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pure_inner_curvature_limit, zeroReadout, limit_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity limitArena.Law actual
    zeroReadout limit_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def pureInnerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pure_inner_curvature_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureInnerCurvatureLimit.pure_inner_curvature_limit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureInnerCurvatureLimit.pureInnerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨pureInnerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureInnerCurvatureLimit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureInnerCurvatureLimit
