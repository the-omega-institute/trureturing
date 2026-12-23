import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the signed-chart branch-disagreement event as a readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction QuarticDepthInfima WeightedCappedLimit
open MovingCapWeakGap ContactProfile ContactCurve ContactJointDirection ContactSlope
open ContactSublevelVolume ContactSignedDensity ContactBranchDisagreementCoefficient ContactBranchActiveLimit

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit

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

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let H := 5*anchorScaleCoefficient rho 1
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let F := 𝓝[>] (0:ℝ)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
          ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {w s : ℝ → ℝ}, Tendsto w F (𝓝 k) → Tendsto s F (𝓝 0) →
        (∀ᶠ t in F, 0 < s t) →
        let d (t : ℝ) := W t-w t
        Tendsto (fun t => d t/s t) F atTop →
        ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
          (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧
            contactHessian rho (t,w t) (y t) = contactInfimum rho (t,w t)) →
          Tendsto (fun t => d t*(volume (read (rho, w t, (s t)^2, (y t).2, t))).toReal/(t*(s t)^4)) F (𝓝 (2*k/(G*H)))

private theorem active_path {rho : ℝ}
    {W : ℝ → ℝ}
    (hW0 : W 0 = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hWD : ContDiffAt ℝ 2 W 0)
    (hAttain : ∀ᶠ p in 𝓝 (0, W 0), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p) :
    let F := 𝓝[>] (0:ℝ)
    let w (t : ℝ) := W t-t
    let s (t : ℝ) := t^2
    Tendsto w F (𝓝 (W 0)) ∧ Tendsto s F (𝓝 0) ∧ (∀ᶠ t in F, 0 < s t) ∧
      Tendsto (fun t => (W t-w t)/s t) F atTop ∧
      ∃ y : ℝ → (ℝ × ℝ) × (ℝ × ℝ), ∀ᶠ t in F, y t ∈ cappedUnitDirections ∧
        contactHessian rho (t,w t) (y t) = contactInfimum rho (t,w t) := by
  intro F w s
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hw : Tendsto w F (𝓝 (W 0)) := by
    simpa only [sub_zero] using ((hWD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub ht)
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hRate : Tendsto (fun t => (W t-w t)/s t) F atTop := by
    apply (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr'
    filter_upwards [hPos] with t ht
    dsimp [w,s]
    rw [sub_sub_cancel]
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

private theorem positive_coefficient {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    0 < 2*k/(G*H) := by
  intro H k G
  obtain ⟨hRho,hA,_,_,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hG
  have hH : 0 < H := by dsimp [H]; positivity
  positivity

private theorem positive_volume_readout :
    ∃ input : Input, 0 < (volume (actual.readout () () input)).toReal := by
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨W,hW0,hWD,hContact,hLimit⟩ := strongly_active_branch_limit hRoot
  have hAttain : ∀ᶠ p in 𝓝 (0, W 0), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p := by
    rw [hW0]
    filter_upwards [hContact] with p hp ht
    obtain ⟨y,hy,hQ,_⟩ := hp ht
    exact ⟨y,hy,hQ⟩
  obtain ⟨hw,hs,hS,hRate,y,hy⟩ := active_path hW0 hWD hAttain
  have hVolume := hLimit (hW0 ▸ hw) hs hS hRate hy
  have hPositiveTime : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hPos, hVol⟩ :=
    (hPositiveTime.and (hVolume.eventually (Ioi_mem_nhds (positive_coefficient hRoot)))).exists
  change 0 < t at hPos
  change 0 < (W t-(W t-t))*(volume (actual.readout () ()
    (rho,W t-t,(t^2)^2,(y t).2,t))).toReal/(t*(t^2)^4) at hVol
  rw [sub_sub_cancel] at hVol
  exact ⟨(rho,W t-t,(t^2)^2,(y t).2,t),
    (mul_pos_iff_of_pos_left hPos).mp ((div_pos_iff_of_pos_right (by positivity)).mp hVol)⟩

private theorem constant_rejected : ¬ arena.Law constantReadout := by
  intro law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  obtain ⟨W,hW0,hWD,hContact,hLimit⟩ := law (rho := rho) hRoot
  have hAttain : ∀ᶠ p in 𝓝 (0, W 0), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p := by
    rw [hW0]
    filter_upwards [hContact] with p hp ht
    obtain ⟨y,hy,hQ,_⟩ := hp ht
    exact ⟨y,hy,hQ⟩
  obtain ⟨hw,hs,hS,hRate,y,hy⟩ := active_path hW0 hWD hAttain
  have hVolume := hLimit (hW0 ▸ hw) hs hS hRate hy
  change Tendsto (fun t => (W t-(W t-t))*(volume (∅ : Event)).toReal/(t*(t^2)^4))
    (𝓝[>] (0:ℝ)) _ at hVolume
  simp only [measure_empty,ENNReal.toReal_zero,mul_zero,zero_div] at hVolume
  exact (positive_coefficient hRoot).ne' (tendsto_nhds_unique hVolume tendsto_const_nhds)

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  obtain ⟨input,hInput⟩ := positive_volume_readout
  refine ⟨(), input, (0,0,0,(0,0),0), ?_⟩
  intro h
  have hEmpty : actual.readout () () (0,0,0,(0,0),0) = ∅ := by
    ext z
    simp [actual, realize, branchDisagreementEvent, branchGate, restoredDepth, contactSamples, depthTriangle]
  rw [h, hEmpty, measure_empty, ENNReal.toReal_zero] at hInput
  exact (lt_irrefl 0) hInput

noncomputable def family :
    Registration arena (type_of% @strongly_active_branch_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@strongly_active_branch_limit, constantReadout, constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual constantReadout constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@strongly_active_branch_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit.strongly_active_branch_limit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit
