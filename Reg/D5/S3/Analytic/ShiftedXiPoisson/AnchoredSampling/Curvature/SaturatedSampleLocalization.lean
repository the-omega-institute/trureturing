import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedSampleLocalization
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the Hessian readout in saturated sample localization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open SaturatedSampleLocalization FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap MovingCapWeakGap
open SaturatedMovingCapWeakGap PureAnchorCurvatureLimit

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedSampleLocalization

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ × ℝ × ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ input =>
    lineHessian (normalizeCost 1 input.1 input.2.1 input.2.2.1) input.2.2.2.1 input.2.2.2.2)
    (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readHessian := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap share : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let k := (3*b/(2*A))^((5 : ℝ)⁻¹)
    (∀ a < k, ∀ᶠ t in 𝓝[>] 0, a < (1-rho/cap t)/t) →
    (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
    ∀ {p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}, (∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections) →
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readHessian (t^5*share t,t^5*(1-share t),cap t,p)
    let Q (t : ℝ) := sInf (H t '' cappedUnitDirections)
    Tendsto (fun t => (H t (p t)-Q t)/t^2) (𝓝[>] 0) (𝓝 0) →
    Tendsto (fun t => capGap (p t)/t) (𝓝[>] 0) (𝓝 k) ∧
    Tendsto (fun t => (rho/cap t-capMean (p t))/t) (𝓝[>] 0) (𝓝 0)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho,hBracket,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hRho : rho ∈ Ioo 0 1 := ⟨
    (by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
    hBracket.2.trans (by norm_num)⟩
  let A := anchorScaleCoefficient rho 1
  let b := leadingGap rho 1
  let k := (3*b/(2*A))^((5 : ℝ)⁻¹)
  let cap (t : ℝ) := rho/(1-t*k)
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hCap : Tendsto cap (𝓝[>] 0) (𝓝 rho) := by
    have hDen : Tendsto (fun t : ℝ => 1-t*k) (𝓝[>] 0) (𝓝 1) := by
      simpa only [zero_mul, sub_zero] using (hT.mul_const k).const_sub 1
    have h := (tendsto_const_nhds (x := rho)).div hDen one_ne_zero
    rw [div_one] at h
    exact h
  have hSlack : ∀ a < k, ∀ᶠ t in 𝓝[>] 0, a < (1-rho/cap t)/t := by
    intro a ha
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [show (1-rho/cap t)/t = k by
      dsimp [cap]
      rw [div_div_cancel₀ hRho.1.ne', show 1-(1-t*k)=t*k by ring,
        mul_div_cancel_left₀ _ (show 0 < t from ht).ne']]
    exact ha
  have hShare : ∀ᶠ _t in 𝓝[>] (0 : ℝ), (0 : ℝ) ∈ Icc 0 1 :=
    .of_forall fun _ => by norm_num
  let p : (ℝ × ℝ) × (ℝ × ℝ) := ((1/2,1),(1,0))
  have hp : p ∈ cappedUnitDirections := by
    norm_num [p, cappedUnitDirections, depthTriangle, euclideanSquare]
  have hImage : (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections = ({0} : Set ℝ) := by
    ext q
    constructor
    · rintro ⟨_,_,rfl⟩
      exact mem_singleton 0
    · intro hq
      exact ⟨p,hp,(mem_singleton_iff.mp hq).symm⟩
  have hNear := law hRoot hCap hSlack hShare (p := fun _ => p) (.of_forall fun _ => hp)
  simp only [zeroReadout, realize, hImage, csInf_singleton, sub_self, zero_div] at hNear
  have hGap := (hNear tendsto_const_nhds).1
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hProduct : Tendsto (fun t : ℝ => (capGap p / t) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hGap.mul hId
  have hConst : Tendsto (fun _ : ℝ => capGap p) (𝓝[>] 0) (𝓝 0) := by
    refine hProduct.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact div_mul_cancel₀ _ (show 0 < t from ht).ne'
  have hEq := tendsto_nhds_unique hConst tendsto_const_nhds
  norm_num [p, capGap, halfGap] at hEq

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (0,0,0,((1/4,1),(1,0))), (0,0,0,((1/2,1),(1,0))), ?_⟩
  have h₁ : ((1/4,1) : ℝ × ℝ) ∈ depthTriangle 1 := by norm_num [depthTriangle]
  have h₂ : ((1/2,1) : ℝ × ℝ) ∈ depthTriangle 1 := by norm_num [depthTriangle]
  change lineHessian (normalizeCost 1 0 0 0) (1/4,1) (1,0) ≠
    lineHessian (normalizeCost 1 0 0 0) (1/2,1) (1,0)
  rw [← limitingHessian_eq h₁, ← limitingHessian_eq h₂,
    anchorHessian_formula (by norm_num) (by norm_num),
    anchorHessian_formula (by norm_num) (by norm_num)]
  norm_num [anchorRayleigh]

noncomputable def saturatedSampleFamily :
    Registration arena (type_of% @saturated_near_minimizers_localize) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@saturated_near_minimizers_localize, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def saturatedSampleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@saturated_near_minimizers_localize) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedSampleLocalization.saturated_near_minimizers_localize.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedSampleLocalization.saturatedSampleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨saturatedSampleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedSampleLocalization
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedSampleLocalization
