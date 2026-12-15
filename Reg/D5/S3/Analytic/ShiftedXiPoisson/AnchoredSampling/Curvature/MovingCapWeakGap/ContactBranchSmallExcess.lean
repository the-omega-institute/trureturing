import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the limiting mixed coefficient as a readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap ContactProfile ContactCurve ContactBranchSmallExcess

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess

private abbrev Input := ℝ × ℝ × (ℝ × ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Input) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ _ input =>
      -(input.2.2.1*(input.1*(input.2.2.2-input.2.1))*
        (-76+106*input.1-72*input.1^2)/(2*(1-input.1)^2)))
    (fun e => nomatch e)

private noncomputable def constantReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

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
    let C (z : ℝ × ℝ) := read (rho,k,z)
    let energy (z : ℝ × ℝ) := A*(z.1^2-k^2)+B/z.1^3-B/k^3+D*(z.2-k)^2
    let K (ε : ℝ) := ∫ z : ℝ × ℝ,
      if 0 < z.1 ∧ z.1 ≤ z.2 ∧ energy z < ε then 4*|C z|/G else 0
    Tendsto (fun ε => K ε / (Real.sqrt ε)^3) (𝓝[>] (0:ℝ))
      (𝓝 (16*k/(3*G*Real.sqrt (5*A))))

private theorem constant_rejected : ¬ arena.Law constantReadout := by
  intro law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let A := anchorScaleCoefficient rho 1
  let G := jointSeparation rho (0,k,k)
  obtain ⟨hRho,hA,_,_,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hG
  have hPos : 0 < 16*k/(3*G*Real.sqrt (5*A)) := by positivity
  dsimp only [arena] at law
  have h := law (rho := rho) hRoot
  dsimp only [constantReadout,realize] at h
  simp only [abs_zero,mul_zero,zero_div,ite_self,integral_zero] at h
  exact hPos.ne' (tendsto_nhds_unique h tendsto_const_nhds)

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), ((1:ℝ)/2,1,(1,1)), ((1:ℝ)/2,1,(1,2)), ?_⟩
  norm_num [actual,realize]

noncomputable def family :
    Registration arena (type_of% @moving_cap_branch_disagreement_small_excess) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_branch_disagreement_small_excess, constantReadout, constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual constantReadout constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_branch_disagreement_small_excess) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess.moving_cap_branch_disagreement_small_excess.audit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess
