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


namespace HessianContinuity

private abbrev Input:= ℝ × ((ℝ × ℝ) × (ℝ × ℝ))
private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => Input) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ α p => lineHessian (normalizeCost α 0 0 p.1) p.2.1 p.2.2)
    (fun e => nomatch e)

private def sample (c : ℝ) : Input := (c,(1,1),(0,0))

private def rejected : Realization signature := by
  classical
  exact realize signature
    (fun _ _ => Function.update (fun _ : Input => (0 : ℝ)) (sample 0) 1)
    (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {α c : ℝ} {z d : ℝ × ℝ}, (c, z) ∈ anchorDomain →
    ContinuousAt (R.readout () α) (c,z,d)

private theorem rejected_law : ¬ arena.Law rejected := by
  classical
  intro hf
  have hd : ((0 : ℝ), (1,1)) ∈ anchorDomain := by norm_num [anchorDomain]
  have h0 := hf (α := 1) (d := (0,0)) hd
  have hsample : ContinuousAt sample 0 := by unfold sample; fun_prop
  have h0' : ContinuousAt (rejected.readout () 1) (sample 0) := h0
  have hComp := h0'.comp (f := sample) hsample
  change ContinuousAt ((Function.update (fun _ : Input => (0 : ℝ)) (sample 0) 1) ∘ sample) 0 at hComp
  have he : (Function.update (fun _ : Input => (0 : ℝ)) (sample 0) 1) ∘ sample =
      Function.update (fun _ : ℝ => (0 : ℝ)) 0 1 := by
    funext x
    have hi : Function.Injective sample := fun a b h => congrArg Prod.fst h
    by_cases hx : x = 0
    · subst x; simp
    · simp [Function.update_of_ne hx, Function.update_of_ne (fun h => hx (hi h))]
  rw [he] at hComp
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds (continuousAt_update_same.mp hComp))

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  let z : ℝ × ℝ := (1/2,1)
  let d : ℝ × ℝ := (1,0)
  refine ⟨1, (0,z,d), (0,z,0), ?_⟩
  change lineHessian (normalizeCost 1 0 0 0) z d ≠ lineHessian (normalizeCost 1 0 0 0) z 0
  have hDepth : z ∈ depthTriangle 1 := by norm_num [z, depthTriangle]
  have hLower := (pure_anchor_curvature_limit (α := 1) zero_lt_one).2.2.1 z d
    (by norm_num [z]) (by norm_num [z]) (by norm_num [z]) (by norm_num [d])
  rw [limitingHessian_eq hDepth] at hLower
  have hZero : lineHessian (normalizeCost 1 0 0 0) z 0 = 0 := by
    simp [lineHessian, iteratedDeriv_const]
  rw [hZero]
  linarith

def family : Registration arena (type_of% @anchorHessian_continuousAt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@anchorHessian_continuousAt, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchorHessian_continuousAt) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit.anchorHessian_continuousAt.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit.HessianContinuity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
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
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HessianContinuity

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
