import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the cancelling approach and strict ray comparisons for the signed cutoff volume. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit Real
open scoped ENNReal symmDiff Topology ContDiff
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

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay


namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def cancellationRayArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let c := 32*k*(√(H*D/(H+D)))^3/(3*jointSeparation rho (0,k,k)*√H)
    let energy (t w : ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho (t,w),t^5,y.1,y.2)
    let Q (t w : ℝ) := sInf (energy t w '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (r T : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < r ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
        ∃ y ∈ cappedUnitDirections, energy t w y = Q t w ∧
          ∀ z ∈ cappedUnitDirections, energy t w z = Q t w →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
      (∀ t w : ℝ, 0 < t → t < T → |w-k| < T → W t < w →
        ∀ y ∈ cappedUnitDirections, energy t w y = Q t w →
          let E (m : ℝ) := normalizedReferenceExcess rho w (t,scaledDepth t y.1,(m,m))
          ∃ m ∈ Ioo (k-r) (k+r), IsMinOn E (Icc (k-r) (k+r)) m ∧
            ∀ v ∈ Icc (k-r) (k+r), E v = E m → v = m) ∧
      let u := D/(H+D)
      let alpha := 7*anchorScaleCoefficient rho 1-rho*deriv (fun v => anchorScaleCoefficient v 1) rho
      let gamma := 2*leadingGap rho 1-rho*deriv (fun v => leadingGap v 1) rho
      let s := (k^2*alpha+gamma/k^3)/(2*D)-k^2
      let At := c*(4*k-3*(k*alpha-3*gamma/(2*k^4))/(H+D)+2*s*u^2/k)
      let Aw := -2*c*u^2/k
      let cancellation := At/(-Aw)
      (3/2 < At/(c*k) ∧ At/(c*k) < 38/25) ∧ Aw < 0 ∧
        HasDerivAt W s 0 ∧ s < cancellation ∧
        ∀ (slope L ε : ℝ), s < slope → 0 < L → 0 < ε →
          ∀ᶠ t in 𝓝[>] (0 : ℝ),
          let w := k+slope*t
          W t < w ∧
          ∀ y ∈ cappedUnitDirections, energy t w y = Q t w →
            let E (m : ℝ) := normalizedReferenceExcess rho w (t,scaledDepth t y.1,(m,m))
            ∀ m ∈ Icc (k-r) (k+r), IsMinOn E (Icc (k-r) (k+r)) m →
            ∀ ell ∈ Icc (-L) L,
              let d := w-W t
              let gate := contactSamples (energy t w) y.2 (Q t w+t^2*E m+t^4*d^2*ell)
              let volumeAt := volume.real
                (branchGate t (fun u => arcsin (t*u)) gate ∆
                  branchGate t (fun u => π-arcsin (t*u)) gate)/(t*d^3)
              (slope < cancellation → c < volumeAt) ∧
              (cancellation < slope → volumeAt < c) ∧
              (slope = cancellation → dist volumeAt c ≤ ε*t)

private theorem moving_cap_fixed_reference_cancellation_ray_zero_rejected : ¬ cancellationRayArena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  obtain ⟨_, _, δ, _, _, _, hδ, hOpt, _⟩ := law hRoot
  let t := δ/2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := by dsimp [t]; linarith
  have hw : |k-k| < δ := by simpa only [sub_self,abs_zero] using hδ
  obtain ⟨y, _, _, hShared⟩ := (hOpt t k ht htδ hw)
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

noncomputable def cancellationRayFamily :
    Registration cancellationRayArena (type_of% @moving_cap_fixed_reference_cancellation_ray) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_fixed_reference_cancellation_ray, zeroReadout, moving_cap_fixed_reference_cancellation_ray_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity cancellationRayArena.Law
    actual zeroReadout moving_cap_fixed_reference_cancellation_ray_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def cancellationRayAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_fixed_reference_cancellation_ray) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay.moving_cap_fixed_reference_cancellation_ray.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay.cancellationRayFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cancellationRayArena⟩
  objectArena := .source ⟨cancellationRayArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cancellationRayArena ⟨cancellationRayFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay
