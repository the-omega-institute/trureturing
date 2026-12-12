import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteOffsetLocalization
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of normalized cost in the finite-offset Hessian localization law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FiniteOffsetLocalization FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap MovingCapWeakGap

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteOffsetLocalization

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ × ℝ × ℝ × (ℝ × ℝ)) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ input =>
    normalizeCost 1 input.1 input.2.1 input.2.2.1 input.2.2.2) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readCost := model.readout () ()
    ∀ {rho w : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap share : ℝ → ℝ},
    Tendsto (fun t : ℝ => (1-rho/cap t)/t) (𝓝[>] 0) (𝓝 w) →
    (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
    ∀ {p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}, (∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections) →
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (fun x => readCost (t^5*share t,t^5*(1-share t),cap t,x)) p.1 p.2
    let Q (t : ℝ) := sInf (H t '' cappedUnitDirections)
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let D := radialScaleCoefficient rho 1
    Tendsto (fun t => (H t (p t)-Q t)/t^2) (𝓝[>] 0) (𝓝 0) →
    ∃ z > 0,
      AllPathWeakGap.centeredProfile A b D w z =
        sInf (AllPathWeakGap.centeredProfile A b D w '' Ioi 0) ∧
      Tendsto (fun t => capGap (p t)/t) (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (fun t => (1-capMean (p t))/t) (𝓝[>] 0) (𝓝 (max w z))

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho,hBracket,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hRho : 0 < rho := (by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1
  have hw : Tendsto (fun t : ℝ => (1-rho/rho)/t) (𝓝[>] 0) (𝓝 0) := by
    simp [hRho.ne', tendsto_const_nhds]
  have hShare : ∀ᶠ _t in 𝓝[>] (0 : ℝ), (0 : ℝ) ∈ Icc 0 1 :=
    .of_forall fun _ => by norm_num
  let p : (ℝ × ℝ) × (ℝ × ℝ) := ((1/2,1),(1,0))
  have hp : p ∈ cappedUnitDirections := by
    norm_num [p, cappedUnitDirections, depthTriangle, euclideanSquare]
  have hNear := law hRoot (cap := fun _ => rho) (share := fun _ => 0)
    hw hShare (p := fun _ => p) (.of_forall fun _ => hp)
  have hZeroH : ∀ q : (ℝ × ℝ) × (ℝ × ℝ), lineHessian (fun _ => 0) q.1 q.2 = 0 := by
    intro q
    simp [lineHessian]
  have hImage : (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections = ({0} : Set ℝ) := by
    ext q
    constructor
    · rintro ⟨_,_,rfl⟩
      exact mem_singleton 0
    · intro hq
      exact ⟨p,hp,(mem_singleton_iff.mp hq).symm⟩
  simp only [zeroReadout, realize, hZeroH, hImage, csInf_singleton, sub_self, zero_div] at hNear
  obtain ⟨z,_,_,hGap,_⟩ := hNear tendsto_const_nhds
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
  refine ⟨(), (0,0,0,(1/4,1)), (0,0,0,(1/2,1)), ?_⟩
  change normalizeCost 1 0 0 0 (1/4,1) ≠ normalizeCost 1 0 0 0 (1/2,1)
  norm_num [normalizeCost]

noncomputable def finiteOffsetFamily :
    Registration arena (type_of% @finite_offset_near_minimizers_localize) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_offset_near_minimizers_localize, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def finiteOffsetAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_offset_near_minimizers_localize) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteOffsetLocalization.finite_offset_near_minimizers_localize.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteOffsetLocalization.finiteOffsetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨finiteOffsetFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteOffsetLocalization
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteOffsetLocalization
