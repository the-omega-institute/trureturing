import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalSampleLocalization
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the Hessian readout in below-threshold sample localization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open SubcriticalSampleLocalization FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap MovingCapWeakGap
open SubcriticalJointWeakGap PureAnchorCurvatureLimit

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalSampleLocalization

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
    ∀ {cap : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
    (∀ᶠ e in 𝓝[>] 0, cap e < rho) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ e in 𝓝[>] 0, share e ∈ Icc 0 1) →
    let delta (e : ℝ) := rho/cap e-1
    Tendsto (fun e => e/(delta e)^5) (𝓝[>] 0) (𝓝 0) →
    let ell (e : ℝ) := quarterRoot (e/delta e)
    let k := (3*leadingGap rho 1/limitSlope rho)^((4 : ℝ)⁻¹)
    ∀ {p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}, (∀ᶠ e in 𝓝[>] 0, p e ∈ cappedUnitDirections) →
    let G (e : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readHessian (e*share e,e*(1-share e),cap e,q)
    let Q (e : ℝ) := sInf (G e '' cappedUnitDirections)
    Tendsto (fun e => (G e (p e)-Q e)/(delta e*ell e)) (𝓝[>] 0) (𝓝 0) →
    Tendsto (fun e => capGap (p e)/ell e) (𝓝[>] 0) (𝓝 k) ∧
    Tendsto (fun e => (1-capMean (p e))/ell e) (𝓝[>] 0) (𝓝 k)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho,hBracket,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hRho : rho ∈ Ioo 0 1 := ⟨
    (by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
    hBracket.2.trans (by norm_num)⟩
  let cap (e : ℝ) := rho/(1+e^(1/10 : ℝ))
  let delta (e : ℝ) := rho/cap e-1
  let ell (e : ℝ) := quarterRoot (e/delta e)
  let k := (3*leadingGap rho 1/limitSlope rho)^((4 : ℝ)⁻¹)
  have hEps : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hId : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow (s : ℝ) (hs : 0 < s) :
      Tendsto (fun e : ℝ => e^s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hs.ne', Function.comp_def] using
      (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto.comp hId
  have hPow := hpow (1/10) (by norm_num)
  have hCap : Tendsto cap (𝓝[>] 0) (𝓝 rho) := by
    simpa [cap, Pi.div_def] using (tendsto_const_nhds (x := rho)).div (hPow.const_add 1) (by norm_num)
  have hSub : ∀ᶠ e in 𝓝[>] (0 : ℝ), cap e < rho := by
    filter_upwards [hEps] with e he
    have hPower := Real.rpow_pos_of_pos he (1/10)
    have hDen : 0 < 1+e^(1/10 : ℝ) := by positivity
    apply (div_lt_iff₀ hDen).2
    nlinarith only [mul_pos hRho.1 hPower]
  have hDelta (e : ℝ) : delta e = e^(1/10 : ℝ) := by
    dsimp [delta,cap]
    rw [div_div_cancel₀ hRho.1.ne']
    ring
  have hSmall : Tendsto (fun e => e/(delta e)^5) (𝓝[>] 0) (𝓝 0) := by
    refine (hpow (1/2) (by norm_num)).congr' ?_
    filter_upwards [hEps] with e he
    rw [hDelta]
    calc
      e^(1/2:ℝ) = e^(1:ℝ)/e^((1/10:ℝ)*5) := by
        rw [← Real.rpow_sub he]
        norm_num
      _ = e/(e^(1/10:ℝ))^5 := by rw [Real.rpow_one,Real.rpow_mul he.le]; norm_cast
  have hShare : ∀ᶠ _e in 𝓝[>] (0 : ℝ), (0 : ℝ) ∈ Icc 0 1 :=
    .of_forall fun _ => by norm_num
  let p : (ℝ × ℝ) × (ℝ × ℝ) := ((1/2,1),(1,0))
  have hp : p ∈ cappedUnitDirections := by
    norm_num [p, cappedUnitDirections, depthTriangle, euclideanSquare]
  have hImage : (fun _q : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections =
      ({0} : Set ℝ) := by
    ext q
    constructor
    · rintro ⟨_,_,rfl⟩
      exact mem_singleton 0
    · intro hq
      exact ⟨p,hp,(mem_singleton_iff.mp hq).symm⟩
  have hNear := law hRoot hCap hSub hShare hSmall (p := fun _ => p) (.of_forall fun _ => hp)
  simp only [zeroReadout, realize, hImage, csInf_singleton, sub_self, zero_div] at hNear
  have hGap : Tendsto (fun e => capGap p/ell e) (𝓝[>] 0) (𝓝 k) :=
    (hNear tendsto_const_nhds).1
  have hPos : ∀ᶠ e in 𝓝[>] 0, 0 < e ∧ 0 < delta e := by
    filter_upwards [hEps] with e he
    exact ⟨he, hDelta e ▸ Real.rpow_pos_of_pos he _⟩
  have hDeltaZero := hPow.congr (fun e => (hDelta e).symm)
  have hEll : Tendsto ell (𝓝[>] 0) (𝓝 0) :=
    (subcritical_scale_limits hPos hDeltaZero hSmall).2.1
  have hProduct : Tendsto (fun e => (capGap p/ell e)*ell e) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hGap.mul hEll
  have hConst : Tendsto (fun _ : ℝ => capGap p) (𝓝[>] 0) (𝓝 0) := by
    refine hProduct.congr' ?_
    filter_upwards [hPos] with e he
    have hEllPos : 0 < ell e := Real.rpow_pos_of_pos (div_pos he.1 he.2) _
    exact div_mul_cancel₀ _ hEllPos.ne'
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

noncomputable def subcriticalSampleFamily :
    Registration arena (type_of% @subcritical_near_minimizers_localize) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@subcritical_near_minimizers_localize, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def subcriticalSampleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@subcritical_near_minimizers_localize) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalSampleLocalization.subcritical_near_minimizers_localize.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalSampleLocalization.subcriticalSampleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨subcriticalSampleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalSampleLocalization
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalSampleLocalization
