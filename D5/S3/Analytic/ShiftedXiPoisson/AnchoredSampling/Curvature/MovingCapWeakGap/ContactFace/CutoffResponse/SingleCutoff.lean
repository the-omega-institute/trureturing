/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoff
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoff
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Weighted feasibility loss and volume remainder for one actual cutoff. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoffChart

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate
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


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SingleCutoffChart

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
  have ht : Tendsto t F (𝓝 0) := continuous_fst.continuousAt.tendsto.comp hp
  have hw : Tendsto w F (𝓝 k) := continuous_snd.continuousAt.tendsto.comp hp
  have hS : ∀ᶠ i in F, i ∈ S := (show ∀ᶠ i in 𝓟 S, i ∈ S from mem_principal_self _).filter_mono inf_le_right
  have hWnear : Tendsto (fun i => W (t i)) F (𝓝 k) := by
    rw [← show W 0 = k from hW₀]
    exact hW.continuousAt.tendsto.comp ht
  have hd : Tendsto d F (𝓝 0) := by simpa only [sub_self] using hw.sub hWnear
  have he : Tendsto e F (𝓝 0) := by
    simpa only [sub_self, abs_zero, add_zero] using (ht.add hd).add (hw.sub_const k).abs
  have hLocal : ∀ᶠ i in F,
      |(x i).2 - (x i).1| ≥ 0 ∧ ‖x i - (k, k)‖ ≤ K * (t i + |w i - k|) ∧
        movingGradient rho ((t i, w i), x i) = 0 ∧
        |((x i).2 - (x i).1) / d i - 1| ≤ K * (t i + |w i - k|) ∧
        |E i (m i) / (d i)^2 - a| ≤ K * (t i + |w i - k|) ∧
        m i ∈ Ioo (k - R) (k + R) ∧
        |m i - (H * (x i).1 + D * (x i).2) / (H + D)| ≤ K * (t i + |w i - k|) * d i := by
    filter_upwards [hS, hp.eventually hRef] with i hi h
    obtain ⟨ht, hd, ⟨hy, hyQ⟩, hm, hMin, _⟩ := hi
    obtain ⟨hClose, hGrad, hGap, r, hr, hrMin, hrUnique, hE, hPos⟩ :=
      (h ht).2 (y i) hy hyQ (sub_pos.mp hd)
    have hEr : E i (m i) = E i r :=
      le_antisymm (hMin (Ioo_subset_Icc_self hr)) (hrMin hm)
    have hmEq : m i = r := hrUnique _ hm hEr
    exact ⟨abs_nonneg _, hClose, hGrad, hGap, hEr.symm ▸ hE, hmEq.symm ▸ hr,
      hmEq.symm ▸ hPos⟩
  have hBase : Tendsto (fun i => t i + |w i - k|) F (𝓝 0) := by
    simpa only [sub_self, abs_zero, add_zero] using ht.add (hw.sub_const k).abs
  have hBound : Tendsto (fun i => K * (t i + |w i - k|)) F (𝓝 0) := by simpa only [mul_zero] using hBase.const_mul K
  have hClose : Tendsto x F (𝓝 (k, k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hLocal.mono fun _ h => h.2.1) hBound
  have hCapRatio : Tendsto (fun i => ((x i).2 - (x i).1) / d i) F (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hBound
    exact hLocal.mono fun _ h => by simpa only [Real.norm_eq_abs] using h.2.2.2.1
  let b (ell : ℝ) (i : I) := E i (m i) / (d i)^2 + (t i)^2 * ell
  have hB (ell : I → ℝ) (hEll : ∀ᶠ i in F, ell i ∈ Icc (-L) L) :
      ∀ᶠ i in F, |b (ell i) i - a| ≤ (K + L) * e i := by
    filter_upwards [hEll, hLocal, hS, ht.eventually (Iic_mem_nhds zero_lt_one)] with i hEll hLoc hi hti
    have hte : t i ≤ e i := by dsimp [e]; linarith only [hi.2.1, abs_nonneg (w i - k)]
    have hbase : t i + |w i - k| ≤ e i := by dsimp [e]; linarith only [hi.2.1]
    have hEll' := abs_le.mpr hEll
    have hTerm : |(t i)^2 * ell i| ≤ L * e i := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hEll' (sq_nonneg _)).trans
        (by rw [mul_comm]; apply mul_le_mul_of_nonneg_left _ hL.le
            nlinarith only [mul_nonneg hi.1.le (sub_nonneg.mpr hti), hte])
    calc
      _ ≤ |E i (m i) / (d i)^2 - a| + |(t i)^2 * ell i| := by
        convert abs_add_le (E i (m i) / (d i)^2 - a) ((t i)^2 * ell i) using 2
        dsimp only [b]
        ring
      _ ≤ (K + L) * e i := by
        rw [add_mul]
        exact add_le_add (hLoc.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hbase hK)) hTerm
  have hBand : ∀ᶠ i in F, |b (l i) i - a| ≤ (K + L) * e i ∧
      b (l i) i - E i (m i) / (d i)^2 ≤ L * (t i)^2 := by
    filter_upwards [hS, hB l (hS.mono fun _ h => h.2.2.2.2.2)] with i hi h
    refine ⟨h,?_⟩
    dsimp only [b]
    rw [add_sub_cancel_left, mul_comm L]
    exact mul_le_mul_of_nonneg_left hi.2.2.2.2.2.2 (sq_nonneg _)
  have hLocalMin : ∀ᶠ i in F, IsLocalMin (E i) (m i) := by
    filter_upwards [hS,hLocal] with i hi loc
    exact hi.2.2.2.2.1.isLocalMin (Icc_mem_nhds loc.2.2.2.2.2.1.1 loc.2.2.2.2.2.1.2)
  obtain ⟨c₀, hc₀, hGrowth⟩ := reference_face_growth_on_filter hRoot (k := k) rfl hK ht hw hd
    (hS.mono fun _ hi => ⟨hi.1,hi.2.1⟩) hClose (hLocal.mono fun _ hi => hi.2.1)
    (hLocal.mono fun _ hi => hi.2.2.2.2.2.2) hLocalMin
  let dir (i : I) := movingJointDirection rho (capAt rho (t i, w i)) (w i) (t i, x i)
  have hNear : ∀ᶠ i in F, 0 < t i ∧ 0 < d i ∧ t i ≤ e i ∧ d i ≤ e i ∧
      |w i - k| ≤ max 1 K * e i ∧ ‖x i - (k, k)‖ ≤ max 1 K * e i ∧ movingGradient rho ((t i, w i), x i) = 0 := by
    filter_upwards [hS, hLocal] with i hi h
    obtain ⟨ht, hd, _, _, _⟩ := hi
    have hE : 0 ≤ e i := by dsimp [e]; positivity
    refine ⟨ht, hd, by dsimp [e]; linarith only [hd, abs_nonneg (w i - k)], by dsimp [e]; linarith only [ht, abs_nonneg (w i - k)],
      ?_, ?_, h.2.2.1⟩
    · exact (show |w i - k| ≤ e i by dsimp [e]; linarith only [ht, hd]).trans
        (le_mul_of_one_le_left hE (le_max_left ..))
    · exact h.2.1.trans (mul_le_mul (le_max_right ..)
        (by dsimp [e]; linarith only [hd]) (by positivity) (hK.trans (le_max_right ..)))
  have hCanonical : ∀ᶠ i in F, (depths (t i, x i), dir i) ∈ cappedUnitDirections ∧
      contactHessian rho (p i) (depths (t i, x i), dir i) = contactInfimum rho (p i) := by
    filter_upwards [hS, hp.eventually (capAt_admissible hRho),
      (ht.prodMk_nhds (hw.prodMk_nhds hClose)).eventually (variable_depth_geometry hRho hk)] with i hi hCap hGeo
    exact canonical_reference hRoot hRho hi.1 hCap.1 hCap.2 hi.2.2.1.1 hi.2.2.1.2 hGeo.1 hGeo.2.2
  let V (ell : ℝ) (i : I) := volume.real (branchDisagreementEvent rho (w i) ((d i)^2 * b ell i) (dir i) (t i))
  have hCapLower : ∀ᶠ i in F, 1 / 2 ≤ ((x i).2 - (x i).1) / d i :=
    hCapRatio.eventually (Ici_mem_nhds (by norm_num))
  obtain ⟨S₁,hS₁,C,hC,J,hJ,hModel⟩ := actual_cutoff_clipping_on_filter hRoot (k := k) rfl
    hL.le (add_nonneg hK hL.le) hc₀ (hK.trans (le_max_right ..)) he
    hNear hCanonical hCapLower hBand hGrowth
  have hAgree : ∀ᶠ i in F, ∀ ell,
      V ell i =
        let gate := contactSamples (contactHessian rho (p i)) (y i).2
          (contactInfimum rho (p i) + (t i)^2 * E i (m i) + (t i)^4 * (d i)^2 * ell)
        let P := branchGate (t i) (fun β => arcsin (t i * β)) gate
        let N := branchGate (t i) (fun β => π - arcsin (t i * β)) gate
        volume.real (P ∆ N) := by
    filter_upwards [hS, hCanonical, hp.eventually (moving_cap_contact_observation_independent hRoot)] with i hi hCan hInv
    intro ell
    have hLevel : contactInfimum rho (p i) + (d i)^2 * b ell i * (t i)^2 =
        contactInfimum rho (p i) + (t i)^2 * E i (m i) + (t i)^4 * (d i)^2 * ell := by
      dsimp only [b]
      field_simp [hi.2.1.ne']
      ring
    obtain ⟨_, hAxis, _⟩ := hInv hi.1 (depths (t i, x i), dir i) hCan.1 hCan.2
      (y i) hi.2.2.1.1 hi.2.2.1.2
    have hGate : contactSamples (contactHessian rho (p i)) (y i).2
        (contactInfimum rho (p i) + (d i)^2 * b ell i * (t i)^2) =
        contactSamples (contactHessian rho (p i)) (dir i)
        (contactInfimum rho (p i) + (d i)^2 * b ell i * (t i)^2) := by
      rcases hAxis with hEq | hEq
      · rw [hEq]
      · rw [hEq]
        exact contactSamples_neg (normalizeCost 1 0 ((t i)^5) (capAt rho (p i))) _
          (contactInfimum rho (p i) + (d i)^2 * b ell i * (t i)^2)
    dsimp only [V, branchDisagreementEvent]
    change (volume.real _) = (volume.real _)
    rw [← hLevel, hGate]
    rfl
  have hPredicate := Filter.eventually_comap.mp (Filter.eventually_inf_principal.mp (hModel.and hAgree))
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hPredicate
  refine ⟨C,hC,J,hJ,S₁,hS₁,min T r,lt_min hT hr,min_le_left ..,?_⟩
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
