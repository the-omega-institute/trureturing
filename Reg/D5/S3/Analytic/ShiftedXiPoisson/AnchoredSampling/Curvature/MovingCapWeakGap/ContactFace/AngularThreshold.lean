import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the angular lowering of the upper cap face threshold. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open JointDirectionReduction
open ProfileHalfGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def angularThresholdArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let G := jointSeparation rho (0,k,k)
    let f (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let q (p : ℝ × ℝ) := sInf (f p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R C δ : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      0 < R ∧ 0 ≤ C ∧ 0 < δ ∧
      ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ →
      (∃ y ∈ cappedUnitDirections, f (t,w) y = q (t,w) ∧
        ∀ z ∈ cappedUnitDirections, f (t,w) z = q (t,w) →
          z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
      ∀ y ∈ cappedUnitDirections, f (t,w) y = q (t,w) → W t < w →
        let x := scaledDepth t y.1
        let d := w-W t
        let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
        let F (r : ℝ) := movingJointProfile rho (t,w,r,r)-movingJointProfile rho (t,w,x)
        let I := Icc (k-R) (k+R)
        ∃ m ∈ Ioo (k-R) (k+R), ∃ a ∈ Ioo (k-R) (k+R),
          IsMinOn E I m ∧ IsMinOn F I a ∧
          (∀ r ∈ I, E r = E m → r = m) ∧ (∀ r ∈ I, F r = F a → r = a) ∧
          |(E m-F a)/(t^2*d^2)-4*D^2*k^2*H^2/(G*(H+D)^2)| ≤ C*(t+|w-k|)

private theorem angular_threshold_zero_rejected : ¬ angularThresholdArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨_, _, _, δ, _, _, _, _, hδ, hOpt⟩ := law hRoot
  let t := δ/2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := by dsimp [t]; linarith
  have hw : |k-k| < δ := by simpa only [sub_self,abs_zero] using hδ
  obtain ⟨y, _, _, hShared⟩ := (hOpt t k ht htδ hw).1
  let u : ℝ × ℝ := (1/2,1)
  let v : ℝ × ℝ := (1/4,1/2)
  have hu : (u,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [u], by norm_num [u], le_rfl⟩, gap_direction_unit⟩
  have hv : (v,gapDirection) ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [v], by norm_num [v], by norm_num [v]⟩, gap_direction_unit⟩
  have hZero (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      zeroReadout.readout () () (capAt rho (t,k),t^5,z.1,z.2) =
        sInf ((fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          zeroReadout.readout () () (capAt rho (t,k),t^5,w.1,w.2)) '' cappedUnitDirections) := by
    change 0 = sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections)
    have hNonempty : cappedUnitDirections.Nonempty := ⟨_,hu⟩
    rw [hNonempty.image_const, csInf_singleton]
  have hU : u = y.1 := (hShared _ hu (hZero _)).1
  have hV : v = y.1 := (hShared _ hv (hZero _)).1
  have hEq := congrArg Prod.snd (hU.trans hV.symm)
  norm_num [u,v] at hEq

noncomputable def angularThresholdFamily :
    Registration angularThresholdArena (type_of% @moving_cap_angular_threshold_shift) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_angular_threshold_shift, zeroReadout, angular_threshold_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity angularThresholdArena.Law
    actual zeroReadout angular_threshold_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def angularThresholdAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_angular_threshold_shift) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold.moving_cap_angular_threshold_shift.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold.angularThresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨angularThresholdArena⟩
  objectArena := .source ⟨angularThresholdArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source angularThresholdArena ⟨angularThresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold
