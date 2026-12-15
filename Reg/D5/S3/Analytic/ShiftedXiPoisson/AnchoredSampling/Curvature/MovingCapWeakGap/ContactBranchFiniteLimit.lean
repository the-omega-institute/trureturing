import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchFiniteLimit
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
open ContactBranchFiniteLimit

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactBranchFiniteLimit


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
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let F := 𝓝[>] (0:ℝ)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
          ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {w s : ℝ → ℝ} {L : ℝ}, Tendsto w F (𝓝 k) → Tendsto s F (𝓝 0) →
        (∀ᶠ t in F, 0 < s t) → Tendsto (fun t => (w t-W t)/s t) F (𝓝 L) →
        ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
          (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧
            contactHessian rho (t,w t) (y t) = contactInfimum rho (t,w t)) →
          Tendsto (fun t => (volume (read (rho,w t,(s t)^2,(y t).2,t))).toReal/(t*(s t)^3)) F
            (𝓝 ((8*D*k/G)*∫ p : ℝ × ℝ, if p.1-p.2 ≤ max 0 L ∧
              H*p.1^2+D*p.2^2+(2*H*D/(H+D))*max 0 (-L)*(p.2-p.1) < 1 then |p.2| else 0))

private theorem threshold_path {rho : ℝ}
    {W : ℝ → ℝ}
    (hWD : ContDiffAt ℝ 2 W 0)
    (hAttain : ∀ᶠ p in 𝓝 (0, W 0), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p) :
    let F := 𝓝[>] (0:ℝ)
    let w (t : ℝ) := W t
    let s (t : ℝ) := t
    Tendsto w F (𝓝 (W 0)) ∧ Tendsto s F (𝓝 0) ∧ (∀ᶠ t in F, 0 < s t) ∧
      Tendsto (fun t => (w t-W t)/s t) F (𝓝 0) ∧
      ∃ y : ℝ → (ℝ × ℝ) × (ℝ × ℝ), ∀ᶠ t in F, y t ∈ cappedUnitDirections ∧
        contactHessian rho (t,w t) (y t) = contactInfimum rho (t,w t) := by
  intro F w s
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hw : Tendsto w F (𝓝 (W 0)) :=
    hWD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hRate : Tendsto (fun t => (w t-W t)/s t) F (𝓝 0) := by
    simp [w]
  refine ⟨hw,ht,hPos,hRate,?_⟩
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

private theorem threshold_limit (model : Realization signature) (law : arena.Law model) :
    ∃ (w s : ℝ → ℝ) (y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (rho c : ℝ), 0 < c ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, 0 < s t) ∧
      Tendsto (fun t =>
        (volume (model.readout () () (rho,w t,(s t)^2,(y t).2,t))).toReal/(t*(s t)^3))
        (𝓝[>] (0:ℝ)) (𝓝 c) := by
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let H := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let G := jointSeparation rho (0,k,k)
  obtain ⟨hRho,hA,_,hD,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  change 0 < D at hD
  have hH : 0 < H := by dsimp [H]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hG
  have hMass : (∫ z : ℝ × ℝ, if z.1-z.2 ≤ 0 ∧ H*z.1^2+D*z.2^2 < 1 then |z.2| else 0) =
      2/(3*D*Real.sqrt H) := by
    simpa only [sub_nonpos] using weighted_half_ellipse_integral hH hD
  obtain ⟨W,hW0,hWD,hContact,hLimit⟩ := law (rho := rho) hRoot
  have hAttain : ∀ᶠ p in 𝓝 (0, W 0), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p := by
    rw [hW0]
    filter_upwards [hContact] with p hp ht
    obtain ⟨y,hy,hQ,_⟩ := hp ht
    exact ⟨y,hy,hQ⟩
  obtain ⟨hw,hs,hS,hRate,y,hy⟩ := threshold_path hWD hAttain
  have hVolume := hLimit (hW0 ▸ hw) hs hS hRate hy
  change Tendsto (fun t => (volume (model.readout () () (rho,W t,t^2,(y t).2,t))).toReal/(t*t^3)) (𝓝[>] (0:ℝ))
    (𝓝 ((8*D*k/G)*∫ z : ℝ × ℝ, if z.1-z.2 ≤ max 0 (0:ℝ) ∧
      H*z.1^2+D*z.2^2+(2*H*D/(H+D))*max 0 (-(0:ℝ))*(z.2-z.1) < 1 then |z.2| else 0)) at hVolume
  simp only [max_self,neg_zero,mul_zero,zero_mul,add_zero] at hVolume
  rw [hMass] at hVolume
  have hPositive : 0 < (8*D*k/G)*(2/(3*D*Real.sqrt H)) := by positivity
  exact ⟨W,id,y,rho,_,hPositive,hS,hVolume⟩

private theorem constant_rejected : ¬ arena.Law constantReadout := by
  intro law
  obtain ⟨w,s,y,rho,c,hc,_,hLimit⟩ := threshold_limit constantReadout law
  change Tendsto (fun t => (volume (∅ : Event)).toReal/(t*(s t)^3)) (𝓝[>] (0:ℝ)) (𝓝 c) at hLimit
  simp only [measure_empty,ENNReal.toReal_zero,zero_div] at hLimit
  exact hc.ne' (tendsto_nhds_unique hLimit tendsto_const_nhds)

private theorem positive_volume_readout :
    ∃ input : Input, 0 < (volume (actual.readout () () input)).toReal := by
  obtain ⟨w,s,y,rho,c,hc,hS,hLimit⟩ := threshold_limit actual (@finite_relative_branch_limit)
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨ht,hs⟩,hVol⟩ := ((hPos.and hS).and
    (hLimit.eventually (Ioi_mem_nhds hc))).exists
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

noncomputable def family :
    Registration arena (type_of% @finite_relative_branch_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_relative_branch_limit, constantReadout, constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual constantReadout constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_relative_branch_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchFiniteLimit.finite_relative_branch_limit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchFiniteLimit.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchFiniteLimit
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

end ContactBranchFiniteLimit
end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
