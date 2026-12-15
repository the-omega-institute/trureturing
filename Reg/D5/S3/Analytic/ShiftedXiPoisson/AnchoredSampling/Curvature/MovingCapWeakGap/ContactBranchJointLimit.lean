import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit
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
open ContactSublevelVolume ContactSignedDensity ContactBranchDisagreementCoefficient ContactBranchJointLimit

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit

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
    let A := anchorScaleCoefficient rho 1
    let B := leadingGap rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*B/(2*A))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let M := -k^2-(k^2*deriv (anchorScaleCoefficient rho) 1+
      deriv (leadingGap rho) 1/k^3)/(2*D)
    let F := 𝓝[>] (0:ℝ)
    let H (t : ℝ) := contactHessian rho (t,k)
    let Q (t : ℝ) := contactInfimum rho (t,k)
    ∀ {s : ℝ → ℝ}, Tendsto s F (𝓝 0) → (∀ᶠ t in F, 0 < s t) →
    ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
    (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧ H t (y t) = Q t) →
    let V (t : ℝ) := (volume (read (rho, k, (s t)^2, (y t).2, t))).toReal/(t*(s t)^3)
    let mass (cut : ℝ) := ∫ w : ℝ × ℝ,
      if w.1-w.2 ≤ cut ∧ 5*A*w.1^2+D*w.2^2<1 then |w.2| else 0
    (∀ L : ℝ, Tendsto (fun t => t/s t) F (𝓝 L) →
      Tendsto V F (𝓝 (8*D*k/G*mass ((-M)*L)))) ∧
    (Tendsto (fun t => t/s t) F atTop → Tendsto V F (𝓝 (32*k/(3*G*Real.sqrt (5*A))))) ∧
    (8*D*k/G*mass 0 = 16*k/(3*G*Real.sqrt (5*A))) ∧
    (∀ cut ≥ Real.sqrt (1/(5*A)+1/D),
      8*D*k/G*mass cut = 32*k/(3*G*Real.sqrt (5*A)))

private theorem positive_volume_readout :
    ∃ input : Input, 0 < (volume (actual.readout () () input)).toReal := by
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let A := anchorScaleCoefficient rho 1
  let k := (3*leadingGap rho 1/(2*A))^((5:ℝ)⁻¹)
  let G := jointSeparation rho (0,k,k)
  let F := 𝓝[>] (0 : ℝ)
  obtain ⟨hRho,hA,_,_,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  obtain ⟨x,_,hX⟩ := chosen_contact_reference (k := k) hRoot rfl
  let y (t : ℝ) := (depths (t,x t),movingJointDirection rho (capAt rho (t,k)) k (t,x t))
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hG
  have hC : 0 < 32*k/(3*G*Real.sqrt (5*A)) := by positivity
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hS : ∀ᶠ t in F, 0 < t^2 := hPos.mono fun _ h => sq_pos_of_pos h
  have hRatio : Tendsto (fun t : ℝ => t/t^2) F atTop := by
    apply (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr'
    filter_upwards [hPos] with t h
    field_simp [h.ne']
  have hVolume := (nominal_joint_branch_limit hRoot (s := fun t => t^2)
    (by simpa using ht.pow 2) hS (y := y) hX).2.1 hRatio
  change Tendsto (fun t => (volume (actual.readout () ()
    (rho,k,(t^2)^2,(y t).2,t))).toReal / (t*(t^2)^3)) F
    (𝓝 (32*k/(3*G*Real.sqrt (5*A)))) at hVolume
  obtain ⟨t,ht⟩ := (hVolume.eventually (Ioi_mem_nhds hC)).exists
  refine ⟨(rho,k,(t^2)^2,(y t).2,t), ?_⟩
  have ht' : 0 < t := by
    by_contra! h
    have hDen : t*(t^2)^3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hDen)) ht
  exact (div_pos_iff_of_pos_right (by positivity : 0 < t*(t^2)^3)).mp ht

private theorem constant_rejected : ¬ arena.Law constantReadout := by
  intro law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let A := anchorScaleCoefficient rho 1
  let k := (3*leadingGap rho 1/(2*A))^((5:ℝ)⁻¹)
  let G := jointSeparation rho (0,k,k)
  let F := 𝓝[>] (0 : ℝ)
  obtain ⟨hRho,hA,_,_,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  obtain ⟨x,_,hX⟩ := chosen_contact_reference (k := k) hRoot rfl
  let y (t : ℝ) := (depths (t,x t),movingJointDirection rho (capAt rho (t,k)) k (t,x t))
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hG
  have hC : 0 < 32*k/(3*G*Real.sqrt (5*A)) := by positivity
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hS : ∀ᶠ t in F, 0 < t^2 := hPos.mono fun _ h => sq_pos_of_pos h
  have hRatio : Tendsto (fun t : ℝ => t/t^2) F atTop := by
    apply (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr'
    filter_upwards [hPos] with t h
    field_simp [h.ne']
  dsimp only [arena] at law
  have hLimit := (law (rho := rho) hRoot (s := fun t => t^2)
    (by simpa using ht.pow 2) hS (y := y) hX).2.1 hRatio
  change Tendsto (fun t : ℝ => (volume (∅ : Event)).toReal / (t*(t^2)^3)) F
    (𝓝 (32*k/(3*G*Real.sqrt (5*A)))) at hLimit
  simp only [measure_empty, ENNReal.toReal_zero, zero_div] at hLimit
  exact hC.ne' (tendsto_nhds_unique hLimit tendsto_const_nhds)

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
    Registration arena (type_of% @nominal_joint_branch_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nominal_joint_branch_limit, constantReadout, constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual constantReadout constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nominal_joint_branch_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit.nominal_joint_branch_limit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit
