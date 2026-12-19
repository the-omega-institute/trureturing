import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchInactiveLimit
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the signed-chart branch-disagreement event as a readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open QuarticDepthInfima WeightedCappedLimit
open MovingCapWeakGap ContactProfile ContactCurve ContactJointDirection ContactSlope
open ContactSublevelVolume ContactSignedDensity ContactBranchDisagreementCoefficient
open ContactBranchSmallExcess
open ContactBranchInactiveLimit

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactBranchInactiveLimit


private abbrev Input := ℝ × ℝ × ℝ × (ℝ × ℝ) × ℝ

private abbrev Event := Set ((ℝ × ℝ) × ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Input) (fun _ => Event)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ _ (rho, k, ε, d, t) => branchDisagreementEvent rho k ε d t)
    (fun e => nomatch e)

private noncomputable def constantReadout : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private noncomputable def inactiveArena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let H := 5*anchorScaleCoefficient rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let F := 𝓝[>] (0:ℝ)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
          ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {w s : ℝ → ℝ}, Tendsto w F (𝓝 k) → Tendsto s F (𝓝 0) →
        (∀ᶠ t in F, 0 < s t) → Tendsto (fun t => (w t-W t)/s t) F atTop →
        ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
          (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧
            contactHessian rho (t,w t) (y t) = contactInfimum rho (t,w t)) →
          Tendsto (fun t => (volume (read (rho,w t,(s t)^2,(y t).2,t))).toReal/(t*(s t)^3)) F
            (𝓝 (32*k/(3*G*Real.sqrt H)))

private theorem positive_offset_path {rho : ℝ}
    {W : ℝ → ℝ}
    (hWD : ContDiffAt ℝ 2 W 0)
    (hAttain : ∀ᶠ p in 𝓝 (0, W 0), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p) :
    let F := 𝓝[>] (0:ℝ)
    let w (t : ℝ) := W t+t
    let s (t : ℝ) := t^2
    Tendsto w F (𝓝 (W 0)) ∧ Tendsto s F (𝓝 0) ∧ (∀ᶠ t in F, 0 < s t) ∧
      Tendsto (fun t => (w t-W t)/s t) F atTop ∧
      ∃ y : ℝ → (ℝ × ℝ) × (ℝ × ℝ), ∀ᶠ t in F, y t ∈ cappedUnitDirections ∧
        contactHessian rho (t,w t) (y t) = contactInfimum rho (t,w t) := by
  intro F w s
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hw : Tendsto w F (𝓝 (W 0)) := by
    simpa only [add_zero] using ((hWD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add ht)
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hRate : Tendsto (fun t => (w t-W t)/s t) F atTop := by
    apply (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr'
    filter_upwards [hPos] with t ht
    dsimp [w,s]
    rw [add_sub_cancel_left]
    field_simp [ht.ne']
  refine ⟨hw,by simpa [s] using ht.pow 2,hPos.mono (fun _ h => sq_pos_of_pos h),hRate,?_⟩
  have hExists : ∀ᶠ t in F, ∃ y ∈ cappedUnitDirections,
      contactHessian rho (t,w t) y = contactInfimum rho (t,w t) := by
    filter_upwards [hPos,(ht.prodMk_nhds hw).eventually hAttain] with t hp h
    exact h hp
  classical
  let y (t : ℝ) := if h : ∃ y ∈ cappedUnitDirections,
    contactHessian rho (t,w t) y = contactInfimum rho (t,w t) then h.choose else ((0,0),(0,0))
  refine ⟨y,?_⟩
  filter_upwards [hExists] with t hex
  simpa only [y,dite_eq_left hex] using hex.choose_spec

private theorem positive_offset_limit (model : Realization signature) (law : inactiveArena.Law model) :
    ∃ (w s : ℝ → ℝ) (y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (rho c : ℝ), 0 < c ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, 0 < s t) ∧
      Tendsto (fun t =>
        (volume (model.readout () () (rho,w t,(s t)^2,(y t).2,t))).toReal/(t*(s t)^3))
        (𝓝[>] (0:ℝ)) (𝓝 c) := by
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let H := 5*anchorScaleCoefficient rho 1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let G := jointSeparation rho (0,k,k)
  obtain ⟨hRho,hA,_,_,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hH : 0 < H := by dsimp [H]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hG
  have hPositive : 0 < 32*k/(3*G*Real.sqrt H) := by positivity
  obtain ⟨W,hW0,hWD,hContact,hLimit⟩ := law (rho := rho) hRoot
  have hAttain : ∀ᶠ p in 𝓝 (0, W 0), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p := by
    rw [hW0]
    filter_upwards [hContact] with p hp ht
    obtain ⟨y,hy,hQ,_⟩ := hp ht
    exact ⟨y,hy,hQ⟩
  obtain ⟨hw,hs,hS,hRate,y,hy⟩ := positive_offset_path hWD hAttain
  have hVolume := hLimit (hW0 ▸ hw) hs hS hRate hy
  exact ⟨fun t => W t+t, fun t => t^2,y,rho,_,hPositive,hS,hVolume⟩

private theorem inactive_constant_rejected : ¬ inactiveArena.Law constantReadout := by
  intro law
  obtain ⟨w,s,y,rho,c,hc,_,hLimit⟩ := positive_offset_limit constantReadout law
  change Tendsto (fun t => (volume (∅ : Event)).toReal/(t*(s t)^3))
    (𝓝[>] (0:ℝ)) (𝓝 c) at hLimit
  simp only [measure_empty,ENNReal.toReal_zero,zero_div] at hLimit
  exact hc.ne' (tendsto_nhds_unique hLimit tendsto_const_nhds)

private theorem positive_volume_readout :
    ∃ input : Input, 0 < (volume (actual.readout () () input)).toReal := by
  obtain ⟨w,s,y,rho,c,hc,hS,hLimit⟩ := positive_offset_limit actual (@unbounded_inactive_branch_limit)
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨ht,hs⟩,hVol⟩ := ((hPos.and hS).and (hLimit.eventually (Ioi_mem_nhds hc))).exists
  exact ⟨(rho,w t,(s t)^2,(y t).2,t),
    (div_pos_iff_of_pos_right (mul_pos ht (pow_pos hs 3))).mp hVol⟩

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  obtain ⟨input,hInput⟩ := positive_volume_readout
  refine ⟨(), input, (0,0,0,(0,0),0), ?_⟩
  intro h
  have hEmpty : actual.readout () () (0,0,0,(0,0),0) = ∅ := by
    ext z
    simp [actual, realize, branchDisagreementEvent, branchGate, restoredDepth,
      contactSamples, depthTriangle]
  rw [h, hEmpty, measure_empty, ENNReal.toReal_zero] at hInput
  exact (lt_irrefl 0) hInput

noncomputable def inactiveFamily :
    Registration inactiveArena (type_of% @unbounded_inactive_branch_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unbounded_inactive_branch_limit, constantReadout, inactive_constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity inactiveArena.Law
    actual constantReadout inactive_constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def inactiveAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unbounded_inactive_branch_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchInactiveLimit.unbounded_inactive_branch_limit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchInactiveLimit.inactiveFamily
  realizationSource := none
  generated := false
  arena := .source ⟨inactiveArena⟩
  objectArena := .source ⟨inactiveArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source inactiveArena ⟨inactiveFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchInactiveLimit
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

end ContactBranchInactiveLimit
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
