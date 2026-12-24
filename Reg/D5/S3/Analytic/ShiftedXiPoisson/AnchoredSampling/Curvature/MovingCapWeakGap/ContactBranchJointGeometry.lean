import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap ContactCurve ContactBranchDisagreementVolume
open ContactBranchSmallExcess ContactBranchJointGeometry

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry

private abbrev Input := ℝ × ℝ × MixedParam

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Input) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ (rho, k, p) => scaledRotatedMixed rho k p) (fun e => nomatch e)

private noncomputable def constantReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {rho k R : ℝ}, anchorRadialNumerator rho = 0 → rho ∈ Ioo 0 1 →
      0 < k → 0 ≤ R →
      ∀ {x : ℝ → ℝ × ℝ}, Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)) →
      ∀ {s : ℝ → ℝ}, Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0) →
      (∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t) →
      ∀ {η : ℝ}, 0 < η →
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ w : ℝ × ℝ, ‖w‖ ≤ R →
        |read (rho, k, t,x t,s t • w+x t)/s t -
          2*radialCoefficient rho rho 1*k*w.2| ≤ η*‖w‖

private theorem constant_rejected : ¬ arena.Law constantReadout := by
  intro law
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let D := radialCoefficient rho rho 1
  obtain ⟨hRho,_,_,hD,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hη : 0 < D*k := mul_pos hD hk
  have hNorm : ‖((0,1) : ℝ × ℝ)‖ = 1 := by
    norm_num [Prod.norm_def, Real.norm_eq_abs]
  dsimp only [arena] at law
  obtain ⟨t, h⟩ := (law hRoot hRho hk (R := 1) zero_le_one
    tendsto_const_nhds ht hPos hη).exists
  have hBound := h (0,1) hNorm.le
  change |0 / t - 2*D*k*1| ≤ D*k*‖((0,1) : ℝ × ℝ)‖ at hBound
  rw [zero_div, zero_sub, abs_neg, mul_one, hNorm, mul_one,
    abs_of_pos (by positivity : 0 < 2*D*k)] at hBound
  nlinarith

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  obtain ⟨rho,_,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  obtain ⟨hRho,_,_,hD,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  refine ⟨(), (rho,k,0,(k,k),(k,k+1)), (rho,k,0,(k,k),(k,k)), ?_⟩
  change scaledRotatedMixed rho k (0,(k,k),(k,k+1)) ≠
    scaledRotatedMixed rho k (0,(k,k),(k,k))
  rw [(scaled_rotation_extension (q := k+1) hRho hk.ne' hk.ne').2,
    (scaled_rotation_extension (q := k) hRho hk.ne' hk.ne').2]
  have hEq : -(k*(rho*(k+1-k))*(-76+106*rho-72*rho^2)/(2*(1-rho)^2)) =
      k*(2*radialCoefficient rho rho 1) := by
    rw [← radial_mixed_identity hRoot hRho]
    ring
  rw [hEq]
  simp only [sub_self, mul_zero, zero_mul, zero_div, neg_zero]
  positivity

noncomputable def family :
    Registration arena (type_of% @centered_mix_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@centered_mix_error, constantReadout, constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual constantReadout constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centered_mix_error) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry.centered_mix_error.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
