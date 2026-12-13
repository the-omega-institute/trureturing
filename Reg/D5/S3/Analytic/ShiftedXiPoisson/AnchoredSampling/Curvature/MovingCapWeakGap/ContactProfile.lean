import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the smooth moving-cap profile. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapWeakGap SignedDirectionGain JointDirectionReduction
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

private abbrev Sample := ℝ × ℝ × ℝ × ℝ × ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Sample) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ input =>
    let (rho, t, w, r, q) := input
    movingJointProfile rho (t,w,r,q)) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readProfile := model.readout () ()
    ∀ {rho r w q : ℝ}, rho ∈ Ioo 0 1 → r ≠ 0 →
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ => readProfile (rho,p)) (0,w,r,q) ∧
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ => jointSeparation (movingCap rho p) (p.1,p.2.2))
      (0,w,r,q) ∧ 0 < jointSeparation (movingCap rho (0,w,r,q)) (0,r,q) ∧
    readProfile (rho,0,w,r,q) = r^2*anchorScaleCoefficient rho 1 +
      (q-w)^2*radialCoefficient rho rho 1 + leadingGap rho 1/r^3

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  have h := (law (rho := 1/2) (r := 1) (w := 0) (q := 0)
    ⟨by norm_num, by norm_num⟩ one_ne_zero).2.2.2
  change (0 : ℝ) = _ at h
  norm_num [anchorScaleCoefficient, leadingGap] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (1/2,0,0,1,0), (1/2,0,0,2,0), ?_⟩
  change movingJointProfile (1/2) (0,0,1,0) ≠ movingJointProfile (1/2) (0,0,2,0)
  have hρ : (1/2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h0 := (moving_joint_profile_extension (w := 0) (q := 0) hρ one_ne_zero).2.2.2
  have h1 := (moving_joint_profile_extension (w := 0) (q := 0) hρ (by norm_num : (2 : ℝ) ≠ 0)).2.2.2
  change movingJointProfile (1/2) (0,0,1,0) = _ at h0
  change movingJointProfile (1/2) (0,0,2,0) = _ at h1
  rw [h0, h1]
  norm_num [anchorScaleCoefficient, leadingGap]

noncomputable def movingProfileFamily :
    Registration arena (type_of% @moving_joint_profile_extension) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_joint_profile_extension, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def movingProfileAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_joint_profile_extension) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile.moving_joint_profile_extension.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile.movingProfileFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨movingProfileFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
