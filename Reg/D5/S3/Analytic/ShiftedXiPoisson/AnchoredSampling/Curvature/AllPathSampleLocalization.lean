import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathSampleLocalization
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the Hessian readout in all-path sample localization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open AllPathSampleLocalization FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap MovingCapWeakGap
open AllPathWeakGap PureAnchorCurvatureLimit

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathSampleLocalization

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
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let D := radialScaleCoefficient rho 1
    let P (w : ℝ) := sInf (centeredProfile A b D w '' Ioi 0)
    ∃ z : ℝ → ℝ,
      (∀ w, 0 < z w ∧ centeredProfile A b D w (z w) = P w) ∧
      ∀ {cap share : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
      (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
      ∀ {p : ℝ → ((ℝ × ℝ) × (ℝ × ℝ))}, (∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections) →
      let H (t : ℝ) (r : (ℝ × ℝ) × (ℝ × ℝ)) := readHessian (t ^ 5 * share t,t ^ 5 * (1 - share t),cap t,r)
      let Q (t : ℝ) := sInf (H t '' cappedUnitDirections)
      let W (t : ℝ) := (1 - rho / cap t) / t
      Tendsto (fun t => (H t (p t) - Q t) / (t ^ 2 * P (W t))) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun t => capGap (p t) / (t * z (W t))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t => (1 - capMean (p t) - t * max (W t) (z (W t))) / (t * z (W t)))
        (𝓝[>] 0) (𝓝 0)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho,hBracket,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hRho : 0 < rho := (by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1
  let p : (ℝ × ℝ) × (ℝ × ℝ) := ((1/2,1),(1,0))
  have hp : p ∈ cappedUnitDirections := by
    norm_num [p,cappedUnitDirections,depthTriangle,euclideanSquare]
  have hImage : (fun _q : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections =
      ({0} : Set ℝ) := by
    ext q
    constructor
    · rintro ⟨_,_,rfl⟩
      exact mem_singleton 0
    · intro hq
      exact ⟨p,hp,(mem_singleton_iff.mp hq).symm⟩
  obtain ⟨z,hz,hLaw⟩ := law hRoot
  have hc : Tendsto (fun _ : ℝ => rho) (𝓝[>] 0) (𝓝 rho) := tendsto_const_nhds
  have hs : ∀ᶠ _t : ℝ in 𝓝[>] 0, (0 : ℝ) ∈ Icc 0 1 := .of_forall fun _ => by norm_num
  have hNear := hLaw (cap := fun _ => rho) (share := fun _ => 0) hc hs
    (p := fun _ => p) (.of_forall fun _ => hp)
  simp only [zeroReadout,realize,hImage,csInf_singleton,sub_self,zero_div,div_self hRho.ne'] at hNear
  have hGap : Tendsto (fun t : ℝ => capGap p / (t * z 0)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [div_self hRho.ne',sub_self,zero_div] using (hNear tendsto_const_nhds).1
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hMul := hGap.mul (hT.mul_const (z 0))
  simp only [zero_mul,mul_zero] at hMul
  have hConst : Tendsto (fun _ : ℝ => capGap p) (𝓝[>] 0) (𝓝 0) := by
    refine hMul.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact div_mul_cancel₀ _ (mul_pos (show 0 < t from ht) (hz 0).1).ne'
  have hEq := tendsto_nhds_unique hConst tendsto_const_nhds
  norm_num [p,capGap,halfGap] at hEq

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

noncomputable def allPathSampleFamily :
    Registration arena (type_of% @all_path_near_minimizers_localize) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@all_path_near_minimizers_localize, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def allPathSampleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@all_path_near_minimizers_localize) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathSampleLocalization.all_path_near_minimizers_localize.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathSampleLocalization.allPathSampleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨allPathSampleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathSampleLocalization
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathSampleLocalization
