import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoff
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the single signed-chart cutoff and feasibility loss. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit Real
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

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoff

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoff

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def singleCutoffArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p, p.1^5, y.1, y.2)
    let Q (p : ℝ × ℝ) := sInf (energy p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R T : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w - k| < T →
        (∃ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) ∧
          ∀ z ∈ cappedUnitDirections, energy (t, w) z = Q (t, w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
        ∀ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) → W t < w →
          let E (r : ℝ) := normalizedReferenceExcess rho w (t, scaledDepth t y.1, (r, r))
          ∃ m ∈ Ioo (k - R) (k + R), IsMinOn E (Icc (k - R) (k + R)) m ∧
            ∀ r ∈ Icc (k - R) (k + R), E r = E m → r = m) ∧
      ∀ L : ℝ, 0 < L → ∃ C ≥ 0, ∃ J ≥ 0, ∃ S > 0, ∃ δ > 0, δ ≤ T ∧
        ∀ t w : ℝ, 0 < t → t < δ → |w - k| < δ → W t < w →
        ∀ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) →
          let x := scaledDepth t y.1
          let d := w - W t
          let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
          ∀ m ∈ Icc (k - R) (k + R), IsMinOn E (Icc (k - R) (k + R)) m →
            ∀ ell ∈ Icc (-L) L,
              let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
              let P := branchGate t (fun β => arcsin (t*β)) gate
              let N := branchGate t (fun β => π-arcsin (t*β)) gate
              let V := volume.real (P ∆ N)
              let b := E m/d^2+t^2*ell
              let Disk := {q : ℝ × ℝ | H*q.1^2+D*q.2^2 ≤ S^2}
              let sample (q : ℝ × ℝ) := x+d • q
              let g (q : ℝ × ℝ) := rotatedSeparation rho w (t,x,sample q)
              let c (q : ℝ × ℝ) := scaledRotatedMixed rho w (t,x,sample q)/d
              let U (q : ℝ × ℝ) := √((g q)^2+4*t^4*d^2*(c q)^2)
              let weight (q : ℝ × ℝ) := 4*|c q|/U q
              let φ (z : (ℝ × ℝ) × ℝ) := normalizedReferenceExcess rho w (t,x,sample z.1)/d^2 -
                t^2*(2*(c z.1)^2/(U z.1+g z.1))*(1-z.2^2)
              let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
              let uncut := {q : (ℝ × ℝ) × ℝ | q.1 ∈ Disk ∧ q.2 ∈ Icc (0:ℝ) 1 ∧ φ q < b}
              |∫ q in uncut \ {q | q.1.1-q.1.2 ≤ (x.2-x.1)/d}, weight q.1 ∂(volume.prod ν)| ≤ C*t^3 ∧
              |V/(t*d^3) - ∫ q, uncut.indicator (fun q => weight q.1) q ∂volume.prod ν| ≤
                C*t^3 + J*d^2*t^2

private theorem moving_cap_fixed_reference_single_cutoff_clipping_zero_rejected : ¬ singleCutoffArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨_, _, δ, _, _, _, hδ, hOpt, _⟩ := law hRoot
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

noncomputable def singleCutoffFamily :
    Registration singleCutoffArena (type_of% @moving_cap_fixed_reference_single_cutoff_clipping) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_fixed_reference_single_cutoff_clipping, zeroReadout, moving_cap_fixed_reference_single_cutoff_clipping_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity singleCutoffArena.Law
    actual zeroReadout moving_cap_fixed_reference_single_cutoff_clipping_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def singleCutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_fixed_reference_single_cutoff_clipping) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoff.moving_cap_fixed_reference_single_cutoff_clipping.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoff.singleCutoffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨singleCutoffArena⟩
  objectArena := .source ⟨singleCutoffArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source singleCutoffArena ⟨singleCutoffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoff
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoff
