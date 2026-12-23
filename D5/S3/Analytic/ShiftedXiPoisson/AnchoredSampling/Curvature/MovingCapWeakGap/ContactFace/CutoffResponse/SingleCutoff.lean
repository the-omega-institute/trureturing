/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoff
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoff
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Weighted feasibility loss and volume remainder for one actual cutoff. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ReferenceChart
import Mathlib.Tactic


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoff

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow

open Filter Set
open scoped Topology ENNReal
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactBranchDisagreementCoefficient MovingCapWeakGap.ContactRegularity MovingCapWeakGap.ContactSublevelVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open MovingCapWeakGap.ContactSignedDensity
open Set Filter Topology
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactDeficit MovingCapWeakGap.CenteredRate.ReferenceRates
open MovingCapWeakGap.ContactFace.UpperFaceMinimum MovingCapWeakGap.ContactBranchDisagreementVolume
open Set MeasureTheory Filter Real Topology
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchDisagreementCoefficient
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactOptimizerInvariantLaw
open scoped symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference

open MovingCapWeakGap.ContactBranchActiveRateGeometry



open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ReferenceChart

theorem moving_cap_fixed_reference_single_cutoff_clipping :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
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
                C*t^3 + J*d^2*t^2 := by
  intro readH rho hRoot k H D energy Q
  let a := H * D / (H + D)
  obtain ⟨hRho, _, _, _, hk, _⟩ := moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨W, R, K, hW₀, hW, hR, hK, hRef⟩ := actual_cutoff_reference_window hRoot
  obtain ⟨T, hT, hWindow⟩ := Metric.eventually_nhds_iff_ball.mp hRef
  refine ⟨W, R, T, hW₀, hW, hR, hT, ?_, ?_⟩
  · intro t w ht htT hw
    have hp : (t, w) ∈ Metric.ball ((0, k) : ℝ × ℝ) T := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht]
      exact ⟨htT, hw⟩
    refine ⟨(hWindow (t, w) hp ht).1, ?_⟩
    intro y hy hQ hAbove E
    obtain ⟨_, _, _, m, hm, hMin, hUnique, _⟩ := (hWindow (t, w) hp ht).2 y hy hQ hAbove
    exact ⟨m, hm, hMin, hUnique⟩
  let Y := (ℝ × ℝ) × (ℝ × ℝ)
  intro L hL
  let I := (ℝ × ℝ) × Y × ℝ × ℝ
  let p (i : I) := i.1
  let t (i : I) := (p i).1
  let w (i : I) := (p i).2
  let y (i : I) := i.2.1
  let m (i : I) := i.2.2.1
  let l (i : I) := i.2.2.2
  let x (i : I) := scaledDepth (t i) (y i).1
  let d (i : I) := w i - W (t i)
  let e (i : I) := t i + d i + |w i - k|
  let Interval := Icc (k - R) (k + R)
  let E (i : I) (r : ℝ) := normalizedReferenceExcess rho (w i) (t i, x i, (r, r))
  let attains (i : I) := y i ∈ cappedUnitDirections ∧ contactHessian rho (p i) (y i) = contactInfimum rho (p i)
  let S : Set I := {i | 0 < t i ∧ 0 < d i ∧ attains i ∧ m i ∈ Interval ∧ IsMinOn (E i) Interval (m i) ∧
    l i ∈ Icc (-L) L}
  let F := comap p (𝓝 ((0, k) : ℝ × ℝ)) ⊓ 𝓟 S
  let _ : F.IsCountablyGenerated := by dsimp [F]; infer_instance
  have hp : Tendsto p F (𝓝 (0, k)) := tendsto_comap.mono_left inf_le_left
  have hS : ∀ᶠ i in F, i ∈ S :=
    (show ∀ᶠ i in 𝓟 S, i ∈ S from mem_principal_self _).filter_mono inf_le_right
  let b (ell : ℝ) (i : I) := E i (m i)/(d i)^2+(t i)^2*ell
  let dir (i : I) := movingJointDirection rho (capAt rho (t i,w i)) (w i) (t i,x i)
  let V (ell : ℝ) (i : I) :=
    volume.real (branchDisagreementEvent rho (w i) ((d i)^2*b ell i) (dir i) (t i))
  obtain ⟨ht,hw,hd,he,hClose,hCapRatio,hBound,hLocal,hBand,hNear,hAgree,S₁,hS₁,C,hC,J,hJ,hModel⟩ :=
    actual_cutoff_data_on_filter hRoot (k := k) rfl hK hL hW₀ hW.continuousAt
      (m := m) (y := y) (l := l) hp hRef hS
  have hS₁pos := (sqrt_nonneg a).trans_lt hS₁
  change (∀ᶠ i in F, ∀ ell, V ell i = _) at hAgree
  have hPredicate := Filter.eventually_comap.mp (Filter.eventually_inf_principal.mp (hModel.and hAgree))
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hPredicate
  refine ⟨C,hC,J,hJ,S₁,hS₁pos,min T r,lt_min hT hr,min_le_left ..,?_⟩
  intro t₀ w₀ ht₀ htt hw₀ hAbove y₀ hy₀ hyQ x₀ d₀ E₀ m₀ hm₀ hMin ell hEll
  have hp₀ : (t₀, w₀) ∈ Metric.ball ((0, k) : ℝ × ℝ) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht₀]
    exact ⟨htt.trans_le (min_le_right ..), hw₀.trans_le (min_le_right ..)⟩
  let i : I := ((t₀,w₀),y₀,m₀,ell)
  have hi : i ∈ S := ⟨ht₀,sub_pos.mpr hAbove,⟨hy₀,hyQ⟩,hm₀,hMin,hEll⟩
  obtain ⟨hLimit,hEq⟩ := hBall (t₀,w₀) hp₀ i rfl hi
  dsimp only at hLimit
  refine ⟨hLimit.1,?_⟩
  have hVolume := hLimit.2
  change |V ell i / _ - _| ≤ _ at hVolume
  rw [hEq ell] at hVolume
  exact hVolume


end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoff
