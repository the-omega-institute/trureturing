/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartRates
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartRates
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform radial estimates and angular weights near the contact curve. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRateGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedLocalGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchActiveRateGeometry MovingCapWeakGap.ContactBranchDisagreementVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.UpperFaceMinimum
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry (CapRotation)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactRegularity
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.UpperFaceMinimum (sampleInclusion)
open Filter Set
open Filter
open Real
open Set Real
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchJointGeometry
open MovingCapWeakGap.ContactBranchVariableGeometry
open Set Filter Topology MeasureTheory Real
open MovingCapWeakGap.ContactBranchVariableGeometry MovingCapWeakGap.ContactFace.UpperFaceMinimum
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedLocalGeometry

theorem stationary_depth_chart_rates
    {rho k R K : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hR : 0 ≤ R) (hK : 0 ≤ K) :
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let G := jointSeparation rho (0, k, k)
    ∃ C ≥ 0, ∃ δ > 0, ∀ {t w d e : ℝ} {x q : ℝ × ℝ},
      0 < t → 0 < d → t ≤ e → d ≤ e → e < δ →
      |w - k| ≤ K * e → ‖x - (k, k)‖ ≤ K * e → ‖q‖ ≤ R →
      movingGradient rho ((t, w), x) = 0 →
      let z := d • q + x
      |normalizedReferenceExcess rho w (t, x, z) / d^2 - (H * q.1^2 + D * q.2^2)| ≤ C * e ∧
      |scaledRotatedMixed rho w (t, x, z) / d - 2 * D * k * q.2| ≤ C * e ∧
      |rotatedSeparation rho w (t, x, z) - G| ≤ C * e := by
  intro H D G
  obtain ⟨C, δ, hC, hδ, hBound⟩ := depth_chart_coefficients hRoot hk hR hK (Kμ := 0) le_rfl
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro t w d e x q ht hd htE hdE he hw hx hq hg z
  have hMean : (movingGradient rho ((t, w), x)).1 + (movingGradient rho ((t, w), x)).2 = 0 := by simp [hg]
  have hComp : (movingGradient rho ((t, w), x)).2 * (x.2 - x.1) = 0 := by simp [hg]
  have hGate : |(movingGradient rho ((t, w), x)).2 * (q.2 - q.1) / d - (0:ℝ)| ≤ 0 * e := by simp [hg]
  obtain ⟨hEnergy, hMix, hSep⟩ := hBound ht hd htE hdE he hw hx hq hMean hComp hGate
  refine ⟨?_, hMix, hSep⟩
  rw [sub_div, div_self (pow_ne_zero 2 hd.ne'), add_zero] at hEnergy
  rw [show 1 - normalizedReferenceExcess rho w (t, x, z) / d^2 - (1 - (H * q.1^2 + D * q.2^2)) =
    -(normalizedReferenceExcess rho w (t, x, z) / d^2 - (H * q.1^2 + D * q.2^2)) by ring, abs_neg] at hEnergy
  exact hEnergy

private theorem stationary_normalized_reference_radial_derivative
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let o : CapRotation := (0, k, (k, k), (k, k))
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ (t w : ℝ) (x v : ℝ × ℝ) (d r : ℝ),
      0 < d →
      let z := x + (d * r) • v
      (t, w, x, x) ∈ Metric.ball o R → (t, w, x, z) ∈ Metric.ball o R →
      movingGradient rho ((t, w), x) = 0 →
      ∃ g : ℝ, HasDerivAt (fun u => normalizedReferenceExcess rho w (t, x, x + (d * u) • v) / d^2) g r ∧
        |g - 2 * r * (H * v.1^2 + D * v.2^2)| ≤ C * max ‖(t, w, x, x) - o‖ ‖(t, w, x, z) - o‖*|r| * ‖v‖^2 := by
  intro o H D
  obtain ⟨hρ, _, _, _, hk, _, hJac, _⟩ := moving_stationary_branch hRoot hkDef
  obtain ⟨CF, RF, hCF, hRF, hFace⟩ := reference_face_difference hρ hk.ne' hJac
  obtain ⟨CN, RN, hCN, hRN, hNormal⟩ := reference_normal_difference hρ hk.ne' hJac
  obtain ⟨RZ, hRZ, hZero⟩ := Metric.eventually_nhds_iff_ball.mp (reference_sample_derivative_zero hρ hk.ne')
  have hDiff := ((referenceSmooth hρ hk.ne').eventually (by norm_num)).mono
    (fun _ h => h.differentiableAt (by norm_num))
  obtain ⟨RD, hRD, hDiffBall⟩ := Metric.eventually_nhds_iff_ball.mp hDiff
  let R := min (min RF RN) (min RZ RD)
  have hR : 0 < R := lt_min (lt_min hRF hRN) (lt_min hRZ hRD)
  refine ⟨CF + 2 * CN, R, by positivity, hR, ?_⟩
  intro t w x v d r hd z hx hz hStationary
  have hRF' : R ≤ RF := (min_le_left ..).trans (min_le_left ..)
  have hRN' : R ≤ RN := (min_le_left ..).trans (min_le_right ..)
  have hRZ' : R ≤ RZ := (min_le_right ..).trans (min_le_left ..)
  have hRD' : R ≤ RD := (min_le_right ..).trans (min_le_right ..)
  have hx' : ((t, w, x) : ℝ × ℝ × ℝ × ℝ) ∈ Metric.ball (0, k, k, k) RZ := by
    have hh := Metric.ball_subset_ball hRZ' hx
    rw [Metric.mem_ball, dist_eq_norm] at hh ⊢
    exact (show ‖((t, w, x) : ℝ × ℝ × ℝ × ℝ) - (0, k, k, k)‖ ≤ ‖((t, w, x, x) : CapRotation) - o‖ by
      simp only [o, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
      exact max_le_max_left _ (max_le_max_left _ (le_max_left _ _))).trans_lt hh
  have hBase := hZero (t, w, x) hx' hStationary
  have hFace0 : faceDerivative rho (t, w, x, x) = 0 :=
    congrArg (fun F : (ℝ × ℝ) →L[ℝ] ℝ => F (1, 1)) hBase
  have hNormal0 : normalDerivative rho (t, w, x, x) = 0 :=
    congrArg (fun F : (ℝ × ℝ) →L[ℝ] ℝ => F (0, 1)) hBase
  have hf := hFace t w x x z (Metric.ball_subset_ball hRF' hx) (Metric.ball_subset_ball hRF' hz)
  have hn := hNormal t w x x z (Metric.ball_subset_ball hRN' hx) (Metric.ball_subset_ball hRN' hz)
  have hZ : z - x = (d * r) • v := by simp [z]
  let M := max ‖(t, w, x, x) - o‖ ‖(t, w, x, z) - o‖
  have hNorm : ‖z - x‖ = d * (|r| * ‖v‖) := by
    rw [hZ, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hd, mul_assoc]
  let F := faceDerivative rho (t, w, x, z)
  let N := normalDerivative rho (t, w, x, z)
  let fErr := F - (2 * H * (d * r * v.1) + 2 * D * (d * r * v.2))
  let nErr := N - 2 * D * (d * r * v.2)
  have hErrF : |fErr| ≤ CF * M * (d * (|r| * ‖v‖)) := by
    rw [hFace0, sub_zero, hNorm] at hf
    change |F - (10 * anchorScaleCoefficient rho 1 * (z.1 - x.1) + 2 * D * (z.2 - x.2))| ≤ _ at hf
    rw [show z.1 - x.1 = d * r * v.1 by simp [z], show z.2 - x.2 = d * r * v.2 by simp [z]] at hf
    convert hf using 3
    dsimp [H]
    ring
  have hErrN : |nErr| ≤ CN * M * (d * (|r| * ‖v‖)) := by
    rw [hNormal0, sub_zero, hNorm] at hn
    change |N - 2 * D * (z.2 - x.2)| ≤ _ at hn
    rw [show z.2 - x.2 = d * r * v.2 by simp [z]] at hn
    exact hn
  let A := (fderiv ℝ (referenceEnergy rho) (t, w, x, z)).comp sampleInclusion
  have hAtZ := hDiffBall (t, w, x, z) (Metric.ball_subset_ball hRD' hz)
  let Q (q : ℝ × ℝ) := normalizedReferenceExcess rho w (t, x, q)
  have hQ : HasFDerivAt Q A z := by
    let embed (q : ℝ × ℝ) : CapRotation := (t, w, x, q)
    have hIncl : HasFDerivAt embed sampleInclusion z := by
      convert sampleInclusion.hasFDerivAt.const_add ((t, w, x, (0, 0)) : CapRotation) using 1
      ext <;> simp [embed, sampleInclusion]
    exact hAtZ.hasFDerivAt.comp z hIncl
  let zPath (u : ℝ) := x + (d * u) • v
  have hZPath : HasDerivAt zPath (d • v) r := by
    simpa [zPath] using (((hasDerivAt_id r).const_mul d).smul_const v).const_add x
  let g := A v / d
  have hDerivative : HasDerivAt (fun u => Q (zPath u) / d^2) g r := by
    have h := (hQ.comp_hasDerivAt r hZPath).div_const (d^2)
    rw [map_smul] at h
    have hg : g = (d • A v) / d^2 := by
      dsimp only [g]
      rw [smul_eq_mul]
      field_simp [hd.ne']
    rw [hg]
    exact h
  refine ⟨g, hDerivative, ?_⟩
  have hA : A v = F * v.1 + N * (v.2 - v.1) := by
    have hBasis : v = v.1 • ((1, 1):ℝ × ℝ) + (v.2 - v.1) • ((0, 1):ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [hBasis]
    rw [map_add, map_smul, map_smul]
    change v.1 * F + (v.2 - v.1) * N = _
    ring
  have hErr : g - 2 * r * (H * v.1^2 + D * v.2^2) = (fErr * v.1 + nErr * (v.2 - v.1)) / d := by
    dsimp [g, fErr, nErr]
    rw [hA]
    field_simp [hd.ne']
    ring
  rw [hErr, abs_div, abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  have hV₁ : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have hV₂ : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
  have hV : |v.2 - v.1| ≤ 2*‖v‖ := by
    have h := (abs_sub v.2 v.1).trans (add_le_add hV₂ hV₁)
    linarith
  calc
    _ ≤ |fErr| * |v.1| + |nErr| * |v.2 - v.1| := by
      simpa only [abs_mul] using abs_add_le (fErr * v.1) (nErr * (v.2 - v.1))
    _ ≤ (CF * M * (d * (|r| * ‖v‖)))*‖v‖+(CN * M * (d * (|r| * ‖v‖))) * (2*‖v‖) :=
      add_le_add (mul_le_mul hErrF hV₁ (abs_nonneg _) ((abs_nonneg _).trans hErrF))
        (mul_le_mul hErrN hV (abs_nonneg _) ((abs_nonneg _).trans hErrN))
    _ = _ := by ring

private theorem local_derivative_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (o : X) (hf : ContDiffAt ℝ 1 f o) :
    ∀ᶠ p in nhds o, DifferentiableAt ℝ f p ∧ ‖fderiv ℝ f p‖ ≤ ‖fderiv ℝ f o‖+1 := by
  have hs : ContinuousAt (fderiv ℝ f) o :=
    (hf.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
  have ht := hs.norm.eventually_lt (g := fun _ => ‖fderiv ℝ f o‖+1) continuousAt_const
    (show ‖fderiv ℝ f o‖ < ‖fderiv ℝ f o‖+1 by linarith)
  filter_upwards [hf.eventually (by norm_num), ht] with q hq hw
  exact ⟨hq.differentiableAt (by norm_num), hw.le⟩

private theorem cutoff_coefficient_derivative_bounds {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let o : CapRotation := (0, k, (k, k), (k, k))
    ∃ L R : ℝ, 0 ≤ L ∧ 0 < R ∧ ∀ (t w : ℝ) (x v : ℝ × ℝ) (d r : ℝ),
      0 < d →
      (t, w, x, x + (d * r) • v) ∈ Metric.ball o R →
      let M (u : ℝ) := capRotationMixed rho (t, w, x, x + (d * u) • v) / d
      let G (u : ℝ) := capRotationSeparation rho (t, w, x, x + (d * u) • v)
      ∃ m' g' : ℝ,
        HasDerivAt M m' r ∧ HasDerivAt G g' r ∧ |m'| ≤ L*‖v‖ ∧ |g'| ≤ d * L*‖v‖ := by
  intro o
  let fm := capRotationMixed rho
  let fg := capRotationSeparation rho
  have hm : ContDiffAt ℝ 1 fm o := (cap_rotation_smooth hRho hk.ne').of_le (by norm_num)
  have hg : ContDiffAt ℝ 1 fg o := (cap_rotation_separation_smooth hRho hk).1
  obtain ⟨R, hR, hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    ((local_derivative_bounds fm o hm).and (local_derivative_bounds fg o hg))
  let L := max (‖fderiv ℝ fm o‖+1) (‖fderiv ℝ fg o‖+1)
  have hL : 0 ≤ L := (add_nonneg (norm_nonneg _) zero_le_one).trans (le_max_left ..)
  refine ⟨L, R, hL, hR, ?_⟩
  intro t w x v d r hd hr M G
  let z := (t, w, x, x + (d * r) • v)
  let e (u : ℝ) : CapRotation := (t, w, x, x + (d * u) • v)
  have hEmbed : HasDerivAt e (d • sampleInclusion v) r := by
    have hPath : HasDerivAt (fun u : ℝ => (d * u) • v) (d • v) r := by
      simpa using (((hasDerivAt_id r).const_mul d).smul_const v)
    have h := sampleInclusion.hasFDerivAt.comp_hasDerivAt r hPath
    rw [map_smul] at h
    have h' := h.const_add ((t, w, x, x):CapRotation)
    apply h'.congr_of_eventuallyEq
    exact Eventually.of_forall (fun u => by ext <;> simp [e, sampleInclusion])
  obtain ⟨⟨hmD, hmN⟩, ⟨hgD, hgN⟩⟩ := hBall z hr
  have hM := (hmD.hasFDerivAt.comp_hasDerivAt r hEmbed).div_const d
  have hG := hgD.hasFDerivAt.comp_hasDerivAt r hEmbed
  rw [map_smul] at hM hG
  have hEq : (d • ((fderiv ℝ fm z) (sampleInclusion v))) / d =
      (fderiv ℝ fm z) (sampleInclusion v) := by
    rw [smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hd.ne']
  rw [hEq] at hM
  have hS : ‖sampleInclusion v‖ = ‖v‖ := by simp [sampleInclusion, Prod.norm_def]
  refine ⟨_, _, hM, hG, ?_, ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [hS]; exact mul_le_mul_of_nonneg_right (hmN.trans (le_max_left ..)) (norm_nonneg _))
  · rw [← Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    have h : ‖(fderiv ℝ fg z) (sampleInclusion v)‖ ≤ L*‖v‖ :=
      (ContinuousLinearMap.le_opNorm (fderiv ℝ fg z) (sampleInclusion v)).trans
      (by rw [hS]; exact mul_le_mul_of_nonneg_right (hgN.trans (le_max_right ..)) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left h hd.le).trans_eq (by ring)

private noncomputable def radialShift (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * p.2.1^2 / (Real.sqrt (p.2.2^2 + 4 * p.1 * p.2.1^2) + p.2.2)

private theorem smooth_radialShift {p : ℝ × ℝ × ℝ}
    (hg : 0 < p.2.2) (hR : 0 < p.2.2^2 + 4 * p.1 * p.2.1^2) :
    ContDiffAt ℝ 1 radialShift p := by
  have hPolynomial : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => q.2.2^2 + 4 * q.1 * q.2.1^2) := by
    fun_prop
  have hSqrt := hPolynomial.contDiffAt.sqrt hR.ne'
  exact (show ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => 2 * q.2.1^2) p by fun_prop).div
    (hSqrt.add (by fun_prop)) (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hg).ne'

private theorem radialShift_fderiv_bounded {P : ℝ × ℝ × ℝ → Prop}
    (hCompact : IsCompact {p | P p})
    (hDomain : ∀ p, P p → 0 < p.2.2 ∧ 0 < p.2.2^2 + 4 * p.1 * p.2.1^2) :
    ∃ K ≥ 0, ∀ p, P p → ‖fderiv ℝ radialShift p‖ ≤ K := by
  have hCont : ContinuousOn (fun p => ‖fderiv ℝ radialShift p‖) {p | P p} := by
    intro p hp
    obtain ⟨hg, hR⟩ := hDomain p hp
    exact (((smooth_radialShift hg hR).fderiv_right
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.norm).continuousWithinAt
  obtain ⟨K, hK⟩ := (hCompact.image_of_continuousOn hCont).bddAbove
  exact ⟨max 0 K, le_max_left .., fun p hp => (hK ⟨p, hp, rfl⟩).trans (le_max_right ..)⟩

private theorem shifted_radial_energy_derivative
    {M : ℝ} {g₀ g₁ : ℝ} (hg₀ : 0 < g₀) :
    ∃ K ≥ 0, ∀ {E c g : ℝ → ℝ} {r t d u e' c' g' : ℝ},
      0 ≤ t → t ≤ 1 → 0 ≤ d → d ≤ 1 → u ∈ Set.Icc (0:ℝ) 1 →
      |c r| ≤ M → g r ∈ Set.Icc g₀ g₁ →
      HasDerivAt E e' r → HasDerivAt c c' r → HasDerivAt g g' r →
      let U (x : ℝ) := Real.sqrt ((g x)^2 + 4 * t^4 * d^2 * (c x)^2)
      let shift (x : ℝ) := 2 * (c x)^2 / (U x + g x)
      ∃ D, HasDerivAt (fun x => E x - t^2 * shift x * (1 - u^2)) D r ∧
        |D - e'| ≤ t^2 * K * max |c'| |g'| := by
  let P (p : ℝ × ℝ × ℝ) := p.1 ∈ Set.Icc (0:ℝ) 1 ∧
    p.2.1 ∈ Set.Icc (-M) M ∧ p.2.2 ∈ Set.Icc g₀ g₁
  have hCompact : IsCompact {p | P p} := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hPos (p : ℝ × ℝ × ℝ) (hp : P p) :
      0 < p.2.2 ∧ 0 < p.2.2^2 + 4 * p.1 * p.2.1^2 := by
    have hg := hg₀.trans_le hp.2.2.1
    have hq := hp.1.1
    exact ⟨hg, add_pos_of_pos_of_nonneg (sq_pos_of_pos hg) (by positivity)⟩
  obtain ⟨K, hK, hBound⟩ := radialShift_fderiv_bounded hCompact hPos
  refine ⟨K, hK, ?_⟩
  intro E c g r t d u e' c' g' ht ht₁ hd hd₁ hu hc hg hE hC hG U shift
  let f (x : ℝ) : ℝ × ℝ × ℝ := (t^4 * d^2, c x, g x)
  have hf : HasDerivAt f (0, c', g') r := (hasDerivAt_const r _).prodMk (hC.prodMk hG)
  have hp : P (f r) := ⟨⟨by positivity, by
    have ht' := pow_le_one₀ ht ht₁ (n := 4)
    have hd' := pow_le_one₀ hd hd₁ (n := 2)
    calc
      _ ≤ 1 * d^2 := mul_le_mul_of_nonneg_right ht' (sq_nonneg d)
      _ ≤ 1 := by simpa only [one_mul] using hd'⟩, abs_le.mp hc, hg⟩
  obtain ⟨hg', hRad⟩ := hPos (f r) hp
  have hF := ((smooth_radialShift hg' hRad).differentiableAt (by norm_num)).hasFDerivAt
  have hShift : HasDerivAt shift ((fderiv ℝ radialShift (f r)) (0, c', g')) r := by
    have h := hF.comp_hasDerivAt r hf
    convert h using 1
    ext x
    dsimp [shift, U, radialShift, f]
    congr 3 <;> ring
  let a := (fderiv ℝ radialShift (f r)) (0, c', g')
  have ha : |a| ≤ K * max |c'| |g'| := by
    have hNorm : ‖((0, c', g') : ℝ × ℝ × ℝ)‖ = max |c'| |g'| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    rw [← Real.norm_eq_abs]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [hNorm]; exact mul_le_mul_of_nonneg_right (hBound (f r) hp) (by positivity)))
  refine ⟨e'-t^2 * a * (1 - u^2), hE.sub ((hShift.const_mul _).mul_const _), ?_⟩
  have hu₂ : 0 ≤ 1 - u^2 := sub_nonneg.mpr (pow_le_one₀ hu.1 hu.2)
  have hu₁ : 1 - u^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  rw [show e'-t^2 * a * (1 - u^2) - e' = -(t^2 * a * (1 - u^2)) by ring, abs_neg,
    abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg hu₂]
  calc
    t^2 * |a| * (1 - u^2) ≤ t^2 * |a| := by
      simpa using mul_le_mul_of_nonneg_left hu₁ (show 0 ≤ t^2 * |a| by positivity)
    _ ≤ t^2 * K * max |c'| |g'| := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)

private theorem angular_coefficients_normalized_bounds
    {g G c c₀ t d ε M : ℝ} (hG : 0 < G) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hc : |c| ≤ M) (hc₀ : |c₀| ≤ M) (hcg : |c - c₀| ≤ ε)
    (hg : G / 2 ≤ g) (hgg : |g - G| ≤ ε) :
    let U := √(g^2 + 4 * t^4 * d^2 * c^2)
    let w := 4 * |c| / U
    let κ := 2 * c^2 / (U + g)
    (0 ≤ w ∧ w ≤ 8 * M / G) ∧ (0 ≤ κ ∧ κ ≤ 2 * M^2 / G) ∧
    |w - 4 * |c₀| / G| ≤ (8 / G + 8 * M / G^2) * ε + (32 * M^3 / G^3) * (t^4 * d^2) := by
  intro U w κ
  have hg₀ : 0 < g := (half_pos hG).trans_le hg
  have hU : g ≤ U := by
    dsimp [U]
    calc
      g = √(g^2) := (sqrt_sq hg₀.le).symm
      _ ≤ _ := sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hU₀ : 0 < U := hg₀.trans_le hU
  have hDen : 0 < U + g := add_pos hU₀ hg₀
  have hGDen : G ≤ U + g := by linarith only [hg, hU]
  have hC2 : c^2 ≤ M^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM])
  have hSym : U^2 - g^2 = 4 * t^4 * d^2 * c^2 := by
    dsimp [U]
    rw [sq_sqrt (by positivity)]
    ring
  have hUdiff : U - g ≤ (4 * M^2 / G) * (t^4 * d^2) := by
    have hQ : (U - g) * (U + g) ≤ (4 * t^4 * d^2) * M^2 := by
      rw [show (U - g) * (U + g) = U^2 - g^2 by ring, hSym]
      exact mul_le_mul_of_nonneg_left hC2 (by positivity)
    have h₀ : U - g ≤ (4 * t^4 * d^2 * M^2) / G :=
      (le_div_iff₀ hG).mpr ((mul_le_mul_of_nonneg_left hGDen (sub_nonneg.mpr hU)).trans hQ)
    convert h₀ using 1
    ring
  have hUerror : |U - G| ≤ ε + (4 * M^2 / G) * (t^4 * d^2) := by
    have h := abs_add_le (U - g) (g - G)
    rw [sub_add_sub_cancel, abs_of_nonneg (sub_nonneg.mpr hU)] at h
    exact h.trans (by linarith only [hUdiff, hgg])
  have hGhalf : 0 < G / 2 := half_pos hG
  have hUb : G / 2 ≤ U := hg.trans hU
  have hwCap : w ≤ 8 * M / G := by
    calc
      _ ≤ 4 * M / U := div_le_div_of_nonneg_right (by linarith only [hc]) hU₀.le
      _ ≤ 4 * M / (G / 2) := div_le_div_of_nonneg_left (by positivity) hGhalf hUb
      _ = _ := by ring
  have hκCap : κ ≤ 2 * M^2 / G := by
    calc
      _ ≤ 2 * M^2 / (U + g) := div_le_div_of_nonneg_right (by linarith only [hC2]) hDen.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hG hGDen
  refine ⟨⟨by dsimp [w]; positivity, hwCap⟩, ⟨by dsimp [κ]; positivity, hκCap⟩, ?_⟩
  have hInv : |U⁻¹ - G⁻¹| ≤ (2 / G^2) * (ε + (4 * M^2 / G) * (t^4 * d^2)) := by
    have hNumerator : U⁻¹ - G⁻¹ = (G - U) / (U * G) := by field_simp
    rw [hNumerator, abs_div, abs_of_pos (mul_pos hU₀ hG), abs_sub_comm]
    calc
      _ ≤ (ε + (4 * M^2 / G) * (t^4 * d^2)) / (U * G) := div_le_div_of_nonneg_right hUerror (by positivity)
      _ ≤ (ε + (4 * M^2 / G) * (t^4 * d^2)) / ((G / 2) * G) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hUb hG.le)
      _ = _ := by ring
  have hFirst : |4 * (|c| - |c₀|) / U| ≤ (8 / G) * ε := by
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), abs_of_pos hU₀]
    have hCdiff := (abs_abs_sub_abs_le_abs_sub c c₀).trans hcg
    calc
      _ ≤ (4 * ε) / U := div_le_div_of_nonneg_right (by linarith only [hCdiff]) hU₀.le
      _ ≤ (4 * ε) / (G / 2) := div_le_div_of_nonneg_left (by positivity) hGhalf hUb
      _ = _ := by ring
  have hSecond : |4 * |c₀| * (U⁻¹ - G⁻¹)| ≤ 4 * M * ((2 / G^2) * (ε + (4 * M^2 / G) * (t^4 * d^2))) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * |c₀|)]
    exact mul_le_mul (by linarith only [hc₀]) hInv (abs_nonneg _) (by positivity)
  rw [show w - 4 * |c₀| / G = 4 * (|c| - |c₀|) / U + 4 * |c₀| * (U⁻¹ - G⁻¹) by dsimp [w]; ring]
  exact (abs_add_le ..).trans ((add_le_add hFirst hSecond).trans_eq (by ring))

theorem actual_radial_cutoff_energy_rate
    {rho k R L : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hR : 0 ≤ R) (hL : 0 ≤ L) :
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let G := jointSeparation rho (0, k, k)
    ∃ C M δ : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ 0 < δ ∧ ∀ {t w d e : ℝ} {x v : ℝ × ℝ},
      0 < t → 0 < d → t ≤ e → d ≤ e → e < δ →
      |w - k| ≤ L * e → ‖x - (k, k)‖ ≤ L * e → ‖v‖ ≤ R →
      movingGradient rho ((t, w), x) = 0 →
      let E (r : ℝ) := normalizedReferenceExcess rho w (t, x, x + (d * r) • v) / d^2
      let c (r : ℝ) := capRotationMixed rho (t, w, x, x + (d * r) • v) / d
      let g (r : ℝ) := capRotationSeparation rho (t, w, x, x + (d * r) • v)
      let U (r : ℝ) := √((g r)^2 + 4 * t^4 * d^2 * (c r)^2)
      let W (r : ℝ) := 4 * |c r| / U r
      let κ (r : ℝ) := 2 * (c r)^2 / (U r + g r)
      ∀ r ∈ Icc 0 R, ∀ u ∈ Icc (0:ℝ) 1,
        let f (r : ℝ) := E r - t^2 * κ r * (1 - u^2)
        |f r - r^2 * (H * v.1^2 + D * v.2^2)| ≤ C * e ∧
        (∃ df, HasDerivAt f df r ∧ |df - 2 * r * (H * v.1^2 + D * v.2^2)| ≤ C * e) ∧
        0 ≤ W r ∧ W r ≤ M ∧
        |W r - 4 * |(2 * D * k) * (r * v.2)| / G| ≤ C * e ∧
        G / 2 ≤ g r := by
  intro H D G
  obtain ⟨hρ, _, _, _, hk₀, _⟩ := moving_stationary_branch hRoot hk
  have hG : 0 < G := by
    obtain ⟨_, _, hG, _⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk₀.ne'
    simpa [G, movingCap] using hG
  obtain ⟨A, hA, δA, hδA, hValue⟩ := stationary_depth_chart_rates hRoot hk (R := R^2)
    (K := L) (sq_nonneg _) hL
  obtain ⟨B, δB, hB, hδB, hEnergyDeriv⟩ := stationary_normalized_reference_radial_derivative hRoot hk
  obtain ⟨J, δJ, hJ, hδJ, hCoeffDeriv⟩ := cutoff_coefficient_derivative_bounds hρ hk₀
  let K := 1 + L + R^2
  have hK : 0 < K := by dsimp [K]; positivity
  let M₀ := |2 * D * k| * R^2 + A + 1
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  obtain ⟨N, hN, hShift⟩ := shifted_radial_energy_derivative (M := M₀) (g₀ := G / 2) (g₁ := G + A) (half_pos hG)
  let C₁ := A + 2 * M₀^2 / G
  let C₂ := B * K * R * R^2 + N * J * R
  let C₃ := (8 / G + 8 * M₀ / G^2) * A + 32 * M₀^3 / G^3
  let δS := min 1 (G / (2 * (A + 1)))
  have hδS : 0 < δS := lt_min zero_lt_one (by positivity)
  let δ := min δA (min (min (δB / K) (δJ / K)) (δS / K))
  have hδ : 0 < δ := lt_min hδA (lt_min (lt_min (div_pos hδB hK) (div_pos hδJ hK)) (div_pos hδS hK))
  refine ⟨C₁ + C₂ + C₃, 8 * M₀ / G, δ, by dsimp [C₁, C₂, C₃]; positivity, by positivity, hδ, ?_⟩
  intro t w d e x v ht hd hte hde he hw hx hv hg E c g U W κ r hr u hu f
  have he₀ : 0 ≤ e := ht.le.trans hte
  have hOneK : 1 ≤ K := by dsimp [K]; linarith only [hL, sq_nonneg R]
  have hKδ : K * e < δS := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp (he.trans_le ((min_le_right ..).trans (min_le_right ..)))
  have hEOne : e ≤ 1 := (le_mul_of_one_le_left he₀ hOneK).trans (hKδ.le.trans (min_le_left ..))
  have hAbs : |r| ≤ R := by simpa only [abs_of_nonneg hr.1] using hr.2
  have hVec : ‖r • v‖ ≤ R^2 := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [pow_two] using mul_le_mul hAbs hv (norm_nonneg _) hR
  obtain ⟨hErrE, hErrc, hErrg⟩ :=
    hValue (q := r • v) ht hd hte hde (he.trans_le (min_le_left ..)) hw hx hVec hg
  let z := x + (d * r) • v
  have hz : d • (r • v) + x = z := by simp [z, smul_smul, add_comm]
  rw [hz] at hErrE hErrc hErrg
  have hQuadratic :
      H * (r • v).1^2 + D * (r • v).2^2 = r^2 * (H * v.1^2 + D * v.2^2) := by
    change H * (r * v.1)^2 + D * (r * v.2)^2 = _
    ring
  rw [hQuadratic] at hErrE
  let c₀ := (2 * D * k) * (r * v.2)
  have hc₀ : |c₀| ≤ |2 * D * k| * R^2 := by
    dsimp [c₀]
    rw [abs_mul (2 * D * k), abs_mul r]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [pow_two] using
      mul_le_mul hAbs ((show |v.2| ≤ ‖v‖ by simpa only [Real.norm_eq_abs] using norm_snd_le v).trans hv) (abs_nonneg _) hR
  have hC₀ : |c₀| ≤ M₀ := hc₀.trans (by dsimp [M₀]; linarith only [hA])
  have hC : |c r| ≤ M₀ := by
    have h := abs_add_le (c r - c₀) c₀
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add hErrc hc₀).trans (by
      have hAe := mul_le_of_le_one_right hA hEOne
      dsimp [M₀]; linarith only [hAe]))
  have hSmall : A * e ≤ G / 2 := by
    have hδ' := hKδ.le.trans (min_le_right ..)
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (A + 1))).mp hδ'
    have hAe := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left he₀ hOneK) (show 0 ≤ A + 1 by positivity)
    nlinarith only [h, hAe, he₀]
  have hg₀ : G / 2 ≤ g r := by
    have hh := (abs_le.mp hErrg).1
    change - (A * e) ≤ g r - G at hh
    linarith only [hh, hSmall]
  have hg₁ : g r ≤ G + A := by
    have hh := (abs_le.mp hErrg).2
    change g r - G ≤ A * e at hh
    linarith only [hh, mul_le_of_le_one_right hA hEOne]
  obtain ⟨⟨hW₀, hWcap⟩, ⟨hκ₀, hκcap⟩, hWerr⟩ := angular_coefficients_normalized_bounds
    hG (mul_nonneg hA he₀) hM₀.le hC hC₀ hErrc hg₀ hErrg
  have hT₂ : t^2 ≤ e := by
    rw [pow_two]
    exact (mul_le_of_le_one_right ht.le (hte.trans hEOne)).trans hte
  have hd₂ : d^2 ≤ 1 := pow_le_one₀ hd.le (hde.trans hEOne)
  have hT₄ : t^4 * d^2 ≤ e := by
    have ht₂ := hT₂.trans hEOne
    rw [show t^4 = t^2 * t^2 by ring]
    exact (mul_le_of_le_one_right (by positivity) hd₂).trans
      ((mul_le_of_le_one_right (sq_nonneg t) ht₂).trans hT₂)
  have hWD : |W r - 4 * |c₀| / G| ≤ C₃ * e := hWerr.trans (by
    dsimp [C₃]
    have hh := mul_le_mul_of_nonneg_left hT₄ (show 0 ≤ 32 * M₀^3 / G^3 by positivity)
    nlinarith only [hh])
  have hEvalue : |f r - r^2 * (H * v.1^2 + D * v.2^2)| ≤ C₁ * e := by
    have hu₀ : 0 ≤ 1 - u^2 := sub_nonneg.mpr (pow_le_one₀ hu.1 hu.2)
    have hu₁ : 1 - u^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
    have hOffset : 0 ≤ t^2 * κ r * (1 - u^2) ∧ t^2 * κ r * (1 - u^2) ≤ (2 * M₀^2 / G) * e := by
      refine ⟨by positivity, ?_⟩
      have hScale := mul_le_mul hT₂ hκcap hκ₀ he₀
      exact (mul_le_of_le_one_right (by positivity) hu₁).trans (hScale.trans_eq (mul_comm ..))
    dsimp only [f]
    have hEq : E r - t^2 * κ r * (1 - u^2) - r^2 * (H * v.1^2 + D * v.2^2) =
        (E r - r^2 * (H * v.1^2 + D * v.2^2)) - (t^2 * κ r * (1 - u^2)) := by ring
    rw [hEq]
    exact (abs_sub ..).trans ((add_le_add hErrE ((abs_of_nonneg hOffset.1).symm ▸ hOffset.2)).trans_eq (by dsimp [C₁]; ring))
  have hBoundZ : ‖z - (k, k)‖ ≤ (L + R^2) * e := by
    have hShiftN : ‖(d * r) • v‖ ≤ e * R^2 := by
      rw [← smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
      exact mul_le_mul hde hVec (norm_nonneg _) he₀
    dsimp [z]
    rw [show x + (d * r) • v - (k, k) = (x - (k, k)) + (d * r) • v by abel]
    calc
      _ ≤ ‖x - (k, k)‖+‖(d * r) • v‖ := norm_add_le ..
      _ ≤ L * e + e * R^2 := add_le_add hx hShiftN
      _ = (L + R^2) * e := by ring
  let o : CapRotation := (0, k, (k, k), (k, k))
  have hNorm (y : ℝ × ℝ) (hy : ‖y - (k, k)‖ ≤ (L + R^2) * e) :
      ‖(t, w, x, y) - o‖ ≤ K * e := by
    change ‖(t - 0, w - k, x - (k, k), y - (k, k))‖ ≤ K * e
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos ht]
    have hLR : (L + R^2) * e ≤ K * e := by dsimp [K]; nlinarith only [he₀]
    have hLE : L * e ≤ (L + R^2) * e := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg R)) he₀
    exact max_le (hte.trans (le_mul_of_one_le_left he₀ hOneK))
      (max_le (hw.trans (hLE.trans hLR)) (max_le (hx.trans (hLE.trans hLR)) (hy.trans hLR)))
  have hX := hNorm x (hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg R)) he₀))
  have hZ := hNorm z hBoundZ
  have hδB' : K * e < δB := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp (he.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))))
  have hδJ' : K * e < δJ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp (he.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..))))
  have hBall {y : ℝ × ℝ} {r : ℝ} (h : ‖(t, w, x, y) - o‖ < r) :
      (t, w, x, y) ∈ Metric.ball o r := by simpa [Metric.mem_ball, dist_eq_norm] using h
  obtain ⟨e', he', hE'⟩ := hEnergyDeriv t w x v d r hd
    (hBall (hX.trans_lt hδB')) (hBall (hZ.trans_lt hδB')) hg
  obtain ⟨c', g', hc', hg', hC', hG'⟩ := hCoeffDeriv t w x v d r hd (hBall (hZ.trans_lt hδJ'))
  obtain ⟨s', hs', hShift'⟩ := hShift ht.le (hte.trans hEOne) hd.le (hde.trans hEOne)
    hu hC ⟨hg₀, hg₁⟩ he' hc' hg'
  have hCbound : |c'| ≤ J * R := hC'.trans (mul_le_mul_of_nonneg_left hv hJ)
  have hGbound : |g'| ≤ J * R := by
    rw [mul_assoc] at hG'
    exact hG'.trans ((mul_le_of_le_one_left (by positivity : 0 ≤ J*‖v‖) (hde.trans hEOne)).trans
      (mul_le_mul_of_nonneg_left hv hJ))
  have hErr' : |s'-2 * r * (H * v.1^2 + D * v.2^2)| ≤ C₂ * e := by
    have hsLarge := hShift'.trans (mul_le_mul (mul_le_mul_of_nonneg_right hT₂ hN)
      (max_le hCbound hGbound) (le_trans (abs_nonneg _) (le_max_left ..)) (by positivity))
    have hELarge := hE'.trans (by
      have hMax := max_le hX hZ
      have hrB := abs_of_nonneg hr.1 ▸ hr.2
      have hvB := pow_le_pow_left₀ (norm_nonneg v) hv 2
      calc
        _ ≤ B * (K * e) * R * R^2 := by gcongr
        _ = _ := rfl)
    have hh := abs_add_le (s'-e') (e'-2 * r * (H * v.1^2 + D * v.2^2))
    rw [sub_add_sub_cancel] at hh
    exact hh.trans ((add_le_add hsLarge hELarge).trans_eq (by dsimp [C₂]; ring))
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  refine ⟨hEvalue.trans ?_, ⟨s', hs', hErr'.trans ?_⟩, hW₀, hWcap, hWD.trans ?_, hg₀⟩ <;>
    apply mul_le_mul_of_nonneg_right _ he₀ <;> linarith only [hC₁, hC₂, hC₃]

theorem cutoff_integrands_continuous_on_chart {rho k : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) (hG : 0 < jointSeparation rho (0, k, k)) :
    let o : CapRotation := (0, k, (k, k), (k, k))
    ∃ δ > 0, ∀ {t w d : ℝ} {x : ℝ × ℝ},
      let p (q : ℝ × ℝ) : CapRotation := (t, w, x, d • q + x)
      let chart := p ⁻¹' Metric.ball o δ
      let E (q : ℝ × ℝ) := normalizedReferenceExcess rho w (t, x, d • q + x) / d^2
      let c (q : ℝ × ℝ) := capRotationMixed rho (p q) / d
      let g (q : ℝ × ℝ) := capRotationSeparation rho (p q)
      let U (q : ℝ × ℝ) := √((g q)^2 + 4 * t^4 * (d * c q)^2)
      let W (q : ℝ × ℝ) := 4 * |c q| / U q
      let κ (q : ℝ × ℝ) := 2 * (c q)^2 / (U q + g q)
      let F (qu : (ℝ × ℝ) × ℝ) := E qu.1 - t^2 * κ qu.1 * (1 - qu.2^2)
      IsOpen chart ∧ ContinuousOn F (chart ×ˢ univ) ∧ ContinuousOn W chart := by
  intro o
  have hEx := (referenceSmooth hRho hk.ne').eventually (by norm_num)
  have hC := (cap_rotation_smooth hRho hk.ne').eventually (by norm_num)
  have hG₀ := (cap_rotation_separation_smooth hRho hk).1.eventually (by norm_num)
  obtain ⟨hCont, hAt⟩ := cap_rotation_separation_limit hRho hk
  have hPos := hCont.eventually (Ioi_mem_nhds (hAt.symm ▸ hG))
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hEx.and (hC.and (hG₀.and hPos)))
  refine ⟨δ, hδ, ?_⟩
  intro t w d x p chart E c g U W κ F
  have hp : Continuous p := by unfold p; fun_prop
  have hChart : IsOpen chart := Metric.isOpen_ball.preimage hp
  have hEx' : ContinuousOn E chart := by
    intro q hq
    have hh := ((hBall (p q) hq).1.continuousAt.comp hp.continuousAt).div_const (d^2)
    exact hh.continuousWithinAt
  have hC' : ContinuousOn c chart := by
    intro q hq
    exact (((hBall (p q) hq).2.1.continuousAt.comp hp.continuousAt).div_const d).continuousWithinAt
  have hG' : ContinuousOn g chart := by
    intro q hq
    exact ((hBall (p q) hq).2.2.1.continuousAt.comp hp.continuousAt).continuousWithinAt
  have hPos' : ∀ q ∈ chart, 0 < g q := fun q hq => (hBall (p q) hq).2.2.2
  have hU : ContinuousOn U chart := by unfold U; fun_prop
  have hU' (q : ℝ × ℝ) (hq : q ∈ chart) : 0 < U q := by
    unfold U
    have h := hPos' q hq
    exact sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (by positivity))
  have hW : ContinuousOn W chart :=
    (hC'.abs.const_mul 4).div hU (fun q hq => (hU' q hq).ne')
  have hκ : ContinuousOn κ chart :=
    ((hC'.pow 2).const_mul 2).div (hU.add hG') (fun q hq => (add_pos (hU' q hq) (hPos' q hq)).ne')
  have hMap : MapsTo Prod.fst (chart ×ˢ (univ : Set ℝ)) chart := fun _ h => h.1
  have hF : ContinuousOn F (chart ×ˢ univ) := by
    have hFirst := hEx'.comp continuous_fst.continuousOn hMap
    have hSecond := hκ.comp continuous_fst.continuousOn hMap
    have hUnit : ContinuousOn (fun qu : (ℝ × ℝ) × ℝ => 1 - qu.2^2) (chart ×ˢ univ) := by fun_prop
    exact hFirst.sub ((hSecond.const_mul (t^2)).mul hUnit)
  exact ⟨hChart, hF, hW⟩

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
