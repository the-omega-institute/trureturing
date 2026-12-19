import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the face-minimum whole-chart volume rate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open scoped ENNReal symmDiff
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open JointDirectionReduction
open ProfileHalfGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactBranchDisagreementVolume
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def faceMinimumChartVolumeArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (energy p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R T : ℝ),
      W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
        ∃ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) ∧
          ∀ z ∈ cappedUnitDirections, energy (t,w) z = Q (t,w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
      ∃ Cprofile ≥ 0, ∃ K ≥ 0, ∃ δ > 0, δ ≤ T ∧
        ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
        ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
          let x := scaledDepth t y.1
          let d := w-W t
          let e := t+|w-k|
          let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
          let I := Icc (k-R) (k+R)
          let plateau := 32*k/(3*G*Real.sqrt H)
          let capCoefficient := 16*k/(3*G*Real.sqrt (H+D))
          ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
            (∀ r ∈ I, E r = E m → r = m) ∧
            ∀ ell : ℝ,
              let b := E m/d^2+t^2*ell
              let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
              let P := branchGate t (fun β => Real.arcsin (t*β)) gate
              let N := branchGate t (fun β => Real.pi-Real.arcsin (t*β)) gate
              let V := volume.real (P ∆ N)/(t*d^3)
              (0 < b → b ≤ H →
                |V-((Real.sqrt b)^3*plateau-capCoefficient*(Real.sqrt (max 0 (b-a)))^3)| ≤
                  Cprofile*(Real.sqrt b)^3*(e+d*Real.sqrt b)) ∧
              (|ell| * t^2 ≤ e → 0 < b ∧ b ≤ H ∧
                |V-(Real.sqrt a)^3*plateau| ≤ K*e)

private theorem face_minimum_chart_volume_rate_zero_rejected : ¬ faceMinimumChartVolumeArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨_, _, δ, _, _, _, hδ, hOpt, _⟩ := law hRoot
  let t := δ/2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := by dsimp [t]; linarith
  have hw : |k-k| < δ := by simpa only [sub_self,abs_zero] using hδ
  obtain ⟨y, _, _, hShared⟩ := hOpt t k ht htδ hw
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

noncomputable def faceMinimumChartVolumeFamily :
    Registration faceMinimumChartVolumeArena (type_of% @face_minimum_chart_volume_rate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@face_minimum_chart_volume_rate, zeroReadout, face_minimum_chart_volume_rate_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity faceMinimumChartVolumeArena.Law
    actual zeroReadout face_minimum_chart_volume_rate_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def faceMinimumChartVolumeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@face_minimum_chart_volume_rate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume.face_minimum_chart_volume_rate.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume.faceMinimumChartVolumeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨faceMinimumChartVolumeArena⟩
  objectArena := .source ⟨faceMinimumChartVolumeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source faceMinimumChartVolumeArena ⟨faceMinimumChartVolumeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume
