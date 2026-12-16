/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FixedReference
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FixedReference
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: First variation of the full signed-chart volume at the fixed-reference face cutoff. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.VolumeReduction
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference

noncomputable section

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

open MovingCapWeakGap.ContactBranchActiveRateGeometry

private theorem face_growth_from_derivative_secant
    {E F : ℝ → ℝ} {a b m K : ℝ}
    (hm : m ∈ Icc a b) (hzero : F m = 0)
    (hDeriv : ∀ r ∈ Icc a b, HasDerivAt E (F r) r)
    (hSlope : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      K * (y - x) ≤ F y - F x) :
    ∀ r ∈ Icc a b, K / 2 * (r - m)^2 ≤ E r - E m := by
  let G (r : ℝ) := E r - K / 2 * (r - m)^2
  let D (r : ℝ) := F r - K * (r - m)
  have hG (r) (hr : r ∈ Icc a b) : HasDerivAt G (D r) r := by
    have hSquare := ((hasDerivAt_id r).sub_const m).pow 2
    have hTerm : HasDerivAt (fun y : ℝ => K / 2 * (y - m)^2) (K * (r - m)) r := by
      convert (hSquare.const_mul (K / 2)) using 1
      · rfl
      · change K * (r - m) = K / 2 * (2 * (r - m)^1 * 1)
        ring
    exact (hDeriv r hr).sub hTerm
  have hCont : ContinuousOn G (Icc a b) :=
    fun r hr => (hG r hr).continuousAt.continuousWithinAt
  intro r hr
  have hShift : G m = E m := by simp [G]
  rcases lt_trichotomy r m with hrm | rfl | hmr
  · have hsub := Icc_subset_Icc hr.1 hm.2
    obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope G D hrm
      (hCont.mono hsub) (fun c hc => hG c (hsub (Ioo_subset_Icc_self hc)))
    have hh := hSlope c (hsub (Ioo_subset_Icc_self hc)) m hm hc.2.le
    have hD : D c ≤ 0 := by dsimp [D]; rw [hzero] at hh; linarith
    rw [hd] at hD
    have hh := (div_le_iff₀ (sub_pos.mpr hrm)).mp hD
    rw [hShift, zero_mul] at hh
    dsimp [G] at hh
    linarith
  · simp
  · have hsub := Icc_subset_Icc hm.1 hr.2
    obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope G D hmr
      (hCont.mono hsub) (fun c hc => hG c (hsub (Ioo_subset_Icc_self hc)))
    have hh := hSlope m hm c (hsub (Ioo_subset_Icc_self hc)) hc.1.le
    have hD : 0 ≤ D c := by dsimp [D]; rw [hzero] at hh; linarith
    rw [hd] at hD
    have hh := (le_div_iff₀ (sub_pos.mpr hmr)).mp hD
    rw [hShift, zero_mul] at hh
    dsimp [G] at hh
    linarith

private theorem reference_face_local_growth {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ t w (x : ℝ × ℝ) m,
      |t| ≤ R → |w-k| ≤ R → ‖x-(k,k)‖ ≤ R → m ∈ Ioo (k-R) (k+R) →
      let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
      IsLocalMin E m →
      ∀ r ∈ Icc (k-R) (k+R), c * (r-m)^2 ≤ E r - E m := by
  obtain ⟨hRho,hA,_,hD,hk,_,hJac,_⟩ := moving_stationary_branch hRoot hkDef
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let K := 5*A+D
  have hK : 0 < K := by dsimp [K,A,D]; positivity
  let o : CapRotation := (0,k,(k,k),(k,k))
  obtain ⟨B,S,hB,hS,hDiff⟩ := reference_face_difference hRho hk.ne' hJac
  obtain ⟨V,hV,hSmooth⟩ := Metric.eventually_nhds_iff_ball.mp
    ((referenceSmooth hRho hk.ne').eventually (by norm_num))
  let R := min (min S V) (K/(B+1)) / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hSmall : R < min (min S V) (K/(B+1)) := by dsimp [R] at hR ⊢; linarith
  have hRS : R < S := hSmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hRV : R < V := hSmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hRB : B * R ≤ K := by
    have hh := (lt_div_iff₀ (by positivity : 0 < B + 1)).mp (hSmall.trans_le (min_le_right _ _))
    nlinarith only [hh,hR]
  refine ⟨K/2, R, by positivity, hR, ?_⟩
  intro t w x m ht hw hx hm E hMin
  let F (r : ℝ) := faceDerivative rho (t,w,x,(r,r))
  have hIn (r : ℝ) (hr : r ∈ Icc (k-R) (k+R)) : ‖(t,w,x,(r,r))-o‖ ≤ R := by
    have hDiag : |r-k| ≤ R := abs_le.mpr ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
    change ‖(t-0,w-k,x-(k,k),(r,r)-(k,k))‖ ≤ R
    have hx' : |x.1 - k| ≤ R ∧ |x.2 - k| ≤ R := by
      simpa [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using hx
    simp only [Prod.norm_def,Real.norm_eq_abs,sub_zero,max_le_iff,Prod.fst_sub,Prod.snd_sub]
    exact ⟨ht,hw,hx',hDiag,hDiag⟩
  have hBall {T : ℝ} {p : CapRotation} (hp : ‖p-o‖ < T) :
      p ∈ Metric.ball o T := by simpa only [Metric.mem_ball,dist_eq_norm] using hp
  have hDeriv (r : ℝ) (hr : r ∈ Icc (k-R) (k+R)) : HasDerivAt E (F r) r :=
    reference_face_slice ((hSmooth _ (hBall ((hIn r hr).trans_lt hRV))).differentiableAt (by norm_num))
  have hmI := Ioo_subset_Icc_self hm
  have hZero : F m = 0 :=
    (hDeriv m hmI).deriv.symm.trans
      hMin.deriv_eq_zero
  apply face_growth_from_derivative_secant hmI hZero hDeriv
  intro r hr q hq hOrd
  have h := hDiff t w x (r,r) (q,q)
    (hBall ((hIn r hr).trans_lt hRS)) (hBall ((hIn q hq).trans_lt hRS))
  have hNorm : ‖((q,q) : ℝ × ℝ)-(r,r)‖ = q-r := by
    simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hOrd)]
  rw [hNorm] at h
  have hBound := (mul_le_mul_of_nonneg_left (max_le (hIn r hr) (hIn q hq)) hB).trans hRB
  have hError := (abs_le.mp h).1
  change -(B * max ‖(t,w,x,(r,r))-o‖ ‖(t,w,x,(q,q))-o‖ * (q-r)) ≤
    F q - F r - (10*A*(q-r)+2*D*(q-r)) at hError
  dsimp [K] at hBound ⊢
  nlinarith only [hError, mul_le_mul_of_nonneg_right hBound (sub_nonneg.mpr hOrd)]

private theorem fixed_cutoff_depth_support {ι : Type*} {F : Filter ι}
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {t w d b : ι → ℝ} {x : ι → ℝ × ℝ} {bmax : ℝ} (hbmax : 0 < bmax)
    (ht : Tendsto t F (𝓝 0)) (hw : Tendsto w F (𝓝 k)) (hd : Tendsto d F (𝓝 0))
    (hPos : ∀ᶠ i in F, 0 < t i ∧ 0 < d i ∧ b i ∈ Ioc 0 bmax)
    (hX : ∀ᶠ i in F,
      let dir := movingJointDirection rho (capAt rho (t i, w i)) (w i) (t i, x i)
      (depths (t i, x i), dir) ∈ cappedUnitDirections ∧
        contactHessian rho (t i, w i) (depths (t i, x i), dir) = contactInfimum rho (t i, w i)) :
    ∃ R > 0, ∀ᶠ i in F, ∀ v : ℝ × ℝ, ∀ a : ℝ,
      let dir := movingJointDirection rho (capAt rho (t i, w i)) (w i) (t i, x i)
      (d i • v + x i, a) ∈ branchDisagreementEvent rho (w i) ((d i)^2 * b i) dir (t i) → ‖v‖ < R := by
  let s (i : ι) := d i * Real.sqrt (b i)
  have hs : Tendsto s F (𝓝 0) := by
    apply squeeze_zero' (f := s) (g := fun i => d i * Real.sqrt bmax)
    · exact hPos.mono fun i h => mul_nonneg h.2.1.le (Real.sqrt_nonneg _)
    · exact hPos.mono fun i h => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.2.2.2) h.2.1.le
    · simpa only [zero_mul] using hd.mul_const (Real.sqrt bmax)
  have hS : ∀ᶠ i in F, 0 < s i := hPos.mono fun _ h => mul_pos h.2.1 (Real.sqrt_pos.mpr h.2.2.1)
  obtain ⟨R, hR, hSupp⟩ := uniform_variable_scaled_depth_support
    ht (hPos.mono fun _ h => h.1) hRoot hk hw hX hs hS
  refine ⟨R * Real.sqrt bmax, by positivity, ?_⟩
  filter_upwards [hPos, hSupp] with i hp hBound
  intro v a dir ha
  let r := Real.sqrt (b i)
  have hr : 0 < r := Real.sqrt_pos.mpr hp.2.2.1
  let q := r⁻¹ • v
  have hDepth : s i • q + x i = d i • v + x i := by
    simp only [s, q, smul_smul]
    change (d i * r * r⁻¹) • v + x i = _
    rw [mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  have hCut : (s i)^2 = (d i)^2 * b i := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt hp.2.2.1.le]
  have hq : ‖q‖ < R := hBound q a (by simpa only [hDepth, hCut] using ha)
  have hv : ‖v‖ < R * r := by
    dsimp [q] at hq
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul] at hq
    exact (div_lt_iff₀ hr).mp hq
  exact hv.trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp.2.2.2) hR.le)

private theorem actual_cutoff_reference_window {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let a := 5 * anchorScaleCoefficient rho 1 * radialCoefficient rho rho 1/
      (5 * anchorScaleCoefficient rho 1 + radialCoefficient rho rho 1)
    ∃ (W : ℝ → ℝ) (R K : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 ≤ K ∧
      ∀ᶠ p in 𝓝 ((0, k) : ℝ × ℝ), 0 < p.1 →
        (∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
          ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
        ∀ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p → W p.1 < p.2 →
          let x := scaledDepth p.1 y.1
          let d := p.2 - W p.1
          let e := p.1 + |p.2 - k|
          let E (r : ℝ) := normalizedReferenceExcess rho p.2 (p.1, x, (r, r))
          ‖x - (k, k)‖ ≤ K * e ∧ movingGradient rho (p, x) = 0 ∧
            |(x.2 - x.1) / d - 1| ≤ K * e ∧
          ∃ m ∈ Ioo (k - R) (k + R), IsMinOn E (Icc (k - R) (k + R)) m ∧
            (∀ r ∈ Icc (k - R) (k + R), E r = E m → r = m) ∧
            |E m / d^2 - a| ≤ K * e ∧
            |m - (5 * anchorScaleCoefficient rho 1 * x.1 + radialCoefficient rho rho 1 * x.2) /
              (5 * anchorScaleCoefficient rho 1 + radialCoefficient rho rho 1)| ≤ K * e * d := by
  intro k a
  obtain ⟨W, R, C, δ, hW₀, hW, hR, hC, hδ, hFace⟩ := moving_cap_upper_face_minimum hRoot
  obtain ⟨U, B, hU₀, _, hU, hB, hUOpt, hGap⟩ := moving_cap_contact_face_rate hRoot
  obtain ⟨V, A, hV₀, hV, hA, hRef⟩ := centered_reference_rates hRoot (k := k) rfl
  have hBall : ∀ᶠ p in 𝓝 ((0, k) : ℝ × ℝ), p ∈ Metric.ball (0, k) δ := Metric.ball_mem_nhds _ hδ
  have hFace' := hBall.mono (fun p hp (ht : 0 < p.1) => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht] at hp
    exact hFace p.1 p.2 ht hp.1 hp.2)
  have hCut : ∀ᶠ p in 𝓝 ((0, k) : ℝ × ℝ), 0 < p.1 → (p.2 ≤ W p.1 ↔ p.2 ≤ U p.1) := by
    filter_upwards [hFace', hUOpt] with p hF hU ht
    obtain ⟨y, hy, hyQ, hW⟩ := (hF ht).1
    obtain ⟨_, _, _, hCut⟩ := hU ht
    exact (hW y hy hyQ).2.symm.trans (hCut y hy hyQ).2
  have hWLim : Tendsto W (𝓝[>] 0) (𝓝 k) := by
    change W 0 = k at hW₀
    rw [← hW₀]
    exact hW.continuousAt.continuousWithinAt
  have hULim : Tendsto U (𝓝[>] 0) (𝓝 k) := by
    change U 0 = k at hU₀
    rw [← hU₀]
    exact hU.continuousAt.continuousWithinAt
  have hEq := (continuous_fst.continuousAt (x := ((0, k) : ℝ × ℝ))).eventually
    (eventually_nhdsWithin_iff.mp (nearby_lower_cuts_eq hWLim hULim hCut))
  let K := (A + B) + C + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨W, R, K, hW₀, hW, hR, hK, ?_⟩
  have he (p : ℝ × ℝ) (ht : 0 < p.1) : 0 ≤ p.1 + |p.2 - k| :=
    add_nonneg ht.le (abs_nonneg _)
  have hSmall : ∀ᶠ p in 𝓝 ((0, k) : ℝ × ℝ), 0 < p.1 → B * (p.1 + |p.2 - k|) < 1 := by
    have h : Continuous (fun p : ℝ × ℝ => B * (|p.1| + |p.2 - k|)) := by fun_prop
    have h₀ : B * (|(0:ℝ)| + |k - k|) < 1 := by simp
    filter_upwards [h.continuousAt.eventually_lt continuousAt_const h₀] with p hp ht
    simpa only [abs_of_pos ht] using hp
  filter_upwards [hFace', hGap, hRef, hEq, hSmall] with p hF hG hV hEq hSm ht
  refine ⟨(hF ht).1, ?_⟩
  intro y hy hyQ hAbove x d e E
  obtain ⟨m, hm, hMin, hUnique, hPosition, hVal⟩ := (hF ht).2 y hy hyQ hAbove
  have hd : 0 < d := sub_pos.mpr hAbove
  obtain ⟨_, _, _, hRates⟩ := hV ht
  obtain ⟨_, _, hClose, hMean, hProd, _⟩ := hRates y hy hyQ
  have hGap' := hG ht y hy hyQ
  rw [← hEq ht, max_eq_right hd.le] at hGap'
  have hGap'' : |(x.2 - x.1) / d - 1| ≤ B * e := by
    rw [← div_self hd.ne', ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact hGap'
  have hNe : x.2 - x.1 ≠ 0 := by
    intro hZero
    rw [hZero, zero_div, zero_sub, abs_neg, abs_one] at hGap''
    exact (not_lt_of_ge hGap'') (hSm ht)
  have hStat : movingGradient rho (p, x) = 0 := by
    have h₂ : (movingGradient rho (p, x)).2 = 0 := (mul_eq_zero.mp hProd).resolve_right hNe
    change (movingGradient rho (p, x)).1 + (movingGradient rho (p, x)).2 = 0 at hMean
    have h₁ : (movingGradient rho (p, x)).1 = 0 := by simpa [h₂] using hMean
    exact Prod.ext h₁ h₂
  have hM {M : ℝ} (h : M ≤ K) : M * e ≤ K * e :=
    mul_le_mul_of_nonneg_right h (he p ht)
  refine ⟨hClose.trans (hM (by dsimp [K]; linarith only [hB, hC])), hStat,
    hGap''.trans (hM (by dsimp [K]; linarith only [hA, hC])), m, hm, hMin, hUnique,
    hVal.trans (hM (by dsimp [K]; linarith only [hA, hB])), ?_⟩
  exact hPosition.trans (mul_le_mul_of_nonneg_right (hM (by dsimp [K]; linarith only [hA, hB])) hd.le)

private theorem disk_norm_bound {H D R : ℝ} (hH : 0 < H) (hD : 0 < D) (hR : 0 ≤ R)
    {p : ℝ × ℝ} (hp : H * p.1^2 + D * p.2^2 ≤ R^2) :
    ‖p‖ ≤ max (R / √H) (R / √D) := by
  have hAbs (q : ℝ) (a : ℝ) (ha : 0 < a) (h : a * q^2 ≤ R^2) : |q| ≤ R / √a := by
    apply (le_div_iff₀ (sqrt_pos.mpr ha)).mpr
    apply le_of_sq_le_sq _ hR
    rw [mul_pow, sq_abs, sq_sqrt ha.le, mul_comm]
    exact h
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le_max (hAbs p.1 H hH (by nlinarith only [hp, mul_nonneg hD.le (sq_nonneg p.2)]))
    (hAbs p.2 D hD (by nlinarith only [hp, mul_nonneg hH.le (sq_nonneg p.1)]))

private theorem ellipse_unit (θ : ℝ) {H D : ℝ} (hH : 0 < H) (hD : 0 < D) :
    let v := (cos θ / √H, sin θ / √D)
    H * v.1^2 + D * v.2^2 = 1 := by
  dsimp
  rw [div_pow, div_pow, sq_sqrt hH.le, sq_sqrt hD.le]
  field_simp
  exact cos_sq_add_sin_sq _

private theorem actual_cutoff_secant_rate_on_filter
    {I : Type*} {F : Filter I} [F.IsCountablyGenerated]
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    {t w d e b₁ b₂ m : I → ℝ} {x : I → ℝ × ℝ}
    {L A c₀ : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (hc₀ : 0 < c₀)
    {K : ℝ} (hK : 0 ≤ K) (he : Tendsto e F (𝓝 0))
    (hNear : ∀ᶠ i in F, 0 < t i ∧ 0 < d i ∧ t i ≤ e i ∧ d i ≤ e i ∧
      |w i - k| ≤ K * e i ∧ ‖x i - (k, k)‖ ≤ K * e i ∧ movingGradient rho ((t i, w i), x i) = 0)
    (hX : ∀ᶠ i in F,
      let dir := movingJointDirection rho (capAt rho (t i, w i)) (w i) (t i, x i)
      (depths (t i, x i), dir) ∈ cappedUnitDirections ∧
        contactHessian rho (t i, w i) (depths (t i, x i), dir) = contactInfimum rho (t i, w i)) :
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let G := jointSeparation rho (0, k, k)
    let a := H * D / (H + D)
    (∀ᶠ i in F, 1 / 2 ≤ ((x i).2 - (x i).1) / d i) →
    (∀ᶠ i in F, |b₁ i - a| ≤ A * e i ∧ |b₂ i - a| ≤ A * e i ∧ b₁ i < b₂ i ∧
      b₂ i - normalizedReferenceExcess rho (w i) (t i, x i, (m i, m i)) / (d i)^2 ≤ L * (t i)^2) →
    (∀ B : ℝ, ∀ᶠ i in F, ∀ q : ℝ × ℝ, ‖q‖ ≤ B →
      q.1 - q.2 = ((x i).2 - (x i).1) / d i →
      c₀ * (((x i).1 + d i * q.1 - m i) / d i)^2 ≤
        (normalizedReferenceExcess rho (w i) (t i, x i, x i + d i • q) -
          normalizedReferenceExcess rho (w i) (t i, x i, (m i, m i))) / (d i)^2) →
    ∃ C ≥ 0, ∀ᶠ i in F,
      let dir := movingJointDirection rho (capAt rho (t i, w i)) (w i) (t i, x i)
      let V (b : ℝ) := volume.real (branchDisagreementEvent rho (w i) ((d i)^2 * b) dir (t i))
      |(V (b₂ i) - V (b₁ i)) / (t i * (d i)^3 * (b₂ i - b₁ i)) -
        16 * k * √a / (G * √H)| ≤ C * e i := by
  intro H D G a hcap hBand hGrowth
  have hGap := hBand.mono fun _ h => h.2.2.1
  have hLevels (b : I → ℝ) (hb : ∀ᶠ i in F, |b i - a| ≤ A * e i) : Tendsto b F (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (g := fun i => A * e i) (.of_forall fun _ => norm_nonneg _)
    · exact hb.mono fun _ h => by simpa only [Real.norm_eq_abs] using h
    · simpa only [mul_zero] using he.const_mul A
  have hb₁ := hLevels b₁ (hBand.mono fun _ h => h.1)
  have hb₂ := hLevels b₂ (hBand.mono fun _ h => h.2.1)
  obtain ⟨hRho, _, _, hD, hk₀, _⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := by dsimp [H]; positivity
  have hG : 0 < G := by
    obtain ⟨_, _, hG, _⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk₀.ne'
    simpa [G, movingCap] using hG
  have ha : 0 < a := by dsimp [a]; positivity
  have ht : Tendsto t F (𝓝 0) := squeeze_zero' (hNear.mono fun _ h => h.1.le)
    (hNear.mono fun _ h => h.2.2.1) he
  have hd : Tendsto d F (𝓝 0) := squeeze_zero' (hNear.mono fun _ h => h.2.1.le)
    (hNear.mono fun _ h => h.2.2.2.1) he
  have hw : Tendsto w F (𝓝 k) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (g := fun i => K * e i) (.of_forall fun _ => norm_nonneg _)
    · exact hNear.mono fun _ h => by simpa only [Real.norm_eq_abs] using h.2.2.2.2.1
    · simpa only [mul_zero] using he.const_mul K
  have hPosB (b : I → ℝ) (hb : Tendsto b F (𝓝 a)) :
      ∀ᶠ i in F, 0 < t i ∧ 0 < d i ∧ b i ∈ Ioc 0 (a + 1) := by
    filter_upwards [hNear, hb.eventually (Ioo_mem_nhds ha (by linarith : a < a + 1))] with i h hb
    exact ⟨h.1, h.2.1, hb.1, hb.2.le⟩
  obtain ⟨R₁, hR₁, hSupp₁⟩ := fixed_cutoff_depth_support hRoot hk (by positivity : 0 < a + 1)
    ht hw hd (hPosB b₁ hb₁) hX
  obtain ⟨R₂, hR₂, hSupp₂⟩ := fixed_cutoff_depth_support hRoot hk (by positivity : 0 < a + 1)
    ht hw hd (hPosB b₂ hb₂) hX
  let R₀ := max R₁ R₂
  let R := √((H + D) * R₀^2) + √a + 1
  have hR : √a < R := by dsimp [R]; linarith only [sqrt_nonneg ((H + D) * R₀^2)]
  have hR₀' : 0 ≤ R := (sqrt_nonneg a).trans hR.le
  let Disk := {q : ℝ × ℝ | H * q.1^2 + D * q.2^2 ≤ R^2}
  let B := 1 + R + max ((R + 1) / √H) ((R + 1) / √D)
  have hBQ : 0 ≤ max ((R + 1) / √H) ((R + 1) / √D) := by positivity
  have hB₁ : 1 ≤ B := by dsimp [B]; linarith only [hR₀', hBQ]
  have hB : 0 ≤ B := zero_le_one.trans hB₁
  have hBR : R ≤ B := by dsimp [B]; linarith only [hBQ]
  have hBigger : max ((R + 1) / √H) ((R + 1) / √D) ≤ B := by dsimp [B]; linarith only [hR₀']
  have hDiskBound (q : ℝ × ℝ) (hq : q ∈ Disk) : ‖q‖ ≤ B := by
    have h := disk_norm_bound hH hD hR₀' hq
    exact h.trans ((max_le_max (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg H))
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg D))).trans hBigger)
  have hUnitBound (v : ℝ × ℝ) (hv : H * v.1^2 + D * v.2^2 = 1) : ‖v‖ ≤ B := by
    have h := disk_norm_bound (p := v) hH hD zero_le_one (R := 1) (by rw [hv, one_pow])
    exact h.trans ((max_le_max (div_le_div_of_nonneg_right (le_add_of_nonneg_left hR₀') (sqrt_nonneg H))
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hR₀') (sqrt_nonneg D))).trans hBigger)
  have hCover (p : ℝ × ℝ) (hp : ‖p‖ ≤ R₀) : p ∈ Disk := by
    have hp₁ : |p.1| ≤ R₀ := (by simpa only [Real.norm_eq_abs] using norm_fst_le p : |p.1| ≤ ‖p‖).trans hp
    have hp₂ : |p.2| ≤ R₀ := (by simpa only [Real.norm_eq_abs] using norm_snd_le p : |p.2| ≤ ‖p‖).trans hp
    have h1 := sq_le_sq.mpr (hp₁.trans (le_abs_self R₀))
    have h2 := sq_le_sq.mpr (hp₂.trans (le_abs_self R₀))
    change H * p.1^2 + D * p.2^2 ≤ R^2
    calc
      _ ≤ (H + D) * R₀^2 := (add_le_add (mul_le_mul_of_nonneg_left h1 hH.le)
        (mul_le_mul_of_nonneg_left h2 hD.le)).trans_eq (by ring)
      _ = (√((H + D) * R₀^2))^2 := (sq_sqrt (by positivity)).symm
      _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) (by dsimp [R]; linarith only [sqrt_nonneg a]) 2
  let sample (i : I) (q : ℝ × ℝ) := x i + d i • q
  let E (i : I) (q : ℝ × ℝ) :=
    normalizedReferenceExcess rho (w i) (t i, x i, sample i q) / (d i)^2
  let c (i : I) (q : ℝ × ℝ) := scaledRotatedMixed rho (w i) (t i, x i, sample i q) / d i
  let g (i : I) (q : ℝ × ℝ) := rotatedSeparation rho (w i) (t i, x i, sample i q)
  let U (i : I) (q : ℝ × ℝ) := √((g i q)^2 + 4 * (t i)^4 * (d i)^2 * (c i q)^2)
  let κ (i : I) (q : ℝ × ℝ) := 2 * (c i q)^2 / (U i q + g i q)
  let W (i : I) (q : ℝ × ℝ) := 4 * |c i q| / U i q
  let φ (i : I) (z : (ℝ × ℝ) × ℝ) := E i z.1 - (t i)^2 * κ i z.1 * (1 - z.2^2)
  let cap (i : I) := ((x i).2 - (x i).1) / d i
  let step (i : I) := b₂ i - b₁ i
  let dir (i : I) := movingJointDirection rho (capAt rho (t i, w i)) (w i) (t i, x i)
  let V (i : I) (b : ℝ) := volume.real (branchDisagreementEvent rho (w i) ((d i)^2 * b) (dir i) (t i))
  let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  let shell (i : I) := {q : (ℝ × ℝ) × ℝ |
    q.1 ∈ Disk ∧ q.1.1 - q.1.2 ≤ cap i ∧ b₁ i ≤ φ i q ∧ φ i q < b₂ i}
  let mass (i : I) := ∫ q, (shell i).indicator (fun z => W i z.1) q ∂volume.prod ν
  let uVec (θ : ℝ) := (cos θ / √H, sin θ / √D)
  obtain ⟨C, M, δ, hC, hM, hδ, hRad⟩ := actual_radial_cutoff_energy_rate hRoot hk hB hK
  obtain ⟨C₀, hC₀, δ₀, hδ₀, hDepth⟩ := stationary_depth_chart_rates hRoot hk hB hK
  obtain ⟨δ₁, hδ₁, hContinuous⟩ := cutoff_integrands_continuous_on_chart hRho hk₀ hG
  obtain ⟨δ₂, hδ₂, hGeo⟩ := Metric.eventually_nhds_iff_ball.mp (variable_depth_geometry hRho hk₀)
  let K₁ := 1 + K + B
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hNearAll : ∀ᶠ i in F, ∀ q ∈ Disk ∪ {0},
      (t i, w i, x i, sample i q) ∈ Metric.ball ((0, k, (k, k), (k, k)) : CapRotation) δ₁ ∧
      (t i, w i, sample i q) ∈ Metric.ball ((0, k, k, k) : Param) δ₂ := by
    have hδ' : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have hl : ∀ᶠ i in F, K₁ * e i < min δ₁ δ₂ := by
      have hh : Tendsto (fun i => K₁ * e i) F (𝓝 0) := by simpa only [mul_zero] using he.const_mul K₁
      exact hh.eventually (Iio_mem_nhds hδ')
    filter_upwards [hNear, hl] with i hi hSmall q hq
    have hqB : ‖q‖ ≤ B := hq.elim (hDiskBound q) (fun h => by simp [show q = 0 from h, hB])
    have he₀ := hi.1.le.trans hi.2.2.1
    have hDs := mul_le_mul hi.2.2.2.1 hqB (norm_nonneg _) he₀
    have hSample : ‖sample i q - (k, k)‖ ≤ (K + B) * e i := by
      dsimp [sample]
      rw [show x i + d i • q - (k, k) = (x i - (k, k)) + d i • q by abel]
      calc
        _ ≤ ‖x i - (k, k)‖ + d i*‖q‖ := by
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hi.2.1] using norm_add_le (x i - (k, k)) (d i • q)
        _ ≤ K * e i + e i * B := add_le_add hi.2.2.2.2.2.1 hDs
        _ = _ := by ring
    have hf : (K + B) * e i ≤ K₁ * e i := by dsimp [K₁]; nlinarith only [he₀]
    have hw₀ : |w i - k| ≤ K₁ * e i := hi.2.2.2.2.1.trans
      (mul_le_mul_of_nonneg_right (by dsimp [K₁]; linarith only [hB]) he₀)
    have hx₀ : ‖x i - (k, k)‖ ≤ K₁ * e i := hi.2.2.2.2.2.1.trans
      (mul_le_mul_of_nonneg_right (by dsimp [K₁]; linarith only [hB]) he₀)
    have ht₀ : t i ≤ K₁ * e i := hi.2.2.1.trans (le_mul_of_one_le_left he₀ (by dsimp [K₁]; linarith only [hK, hB]))
    have hNorm₂ : ‖(t i, w i, sample i q) - ((0, k, k, k) : Param)‖ ≤ K₁ * e i := by
      change ‖(t i - 0, w i - k, sample i q - (k, k))‖ ≤ _
      rw [Prod.norm_def, Prod.norm_def, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hi.1]
      exact max_le ht₀ (max_le hw₀ (hSample.trans hf))
    have hNorm₁ : ‖(t i, w i, x i, sample i q) - ((0, k, (k, k), (k, k)) : CapRotation)‖ ≤ K₁ * e i := by
      change ‖(t i - 0, w i - k, x i - (k, k), sample i q - (k, k))‖ ≤ _
      rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hi.1]
      exact max_le ht₀ (max_le hw₀ (max_le hx₀ (hSample.trans hf)))
    rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm]
    exact ⟨(hNorm₁.trans_lt hSmall).trans_le (min_le_left ..), (hNorm₂.trans_lt hSmall).trans_le (min_le_right ..)⟩
  have hCont : ∀ᶠ i in F, ContinuousOn (φ i) (Disk ×ˢ univ) ∧ ContinuousOn (W i) Disk := by
    filter_upwards [hNearAll] with i hi
    obtain ⟨_, hF, hW⟩ := hContinuous (t := t i) (w := w i) (d := d i) (x := x i)
    have hSub : Disk ⊆ (fun q => (t i, w i, x i, d i • q + x i)) ⁻¹'
        Metric.ball ((0, k, (k, k), (k, k)) : CapRotation) δ₁ := by
      intro q hq
      simpa [sample, add_comm] using (hi q (Or.inl hq)).1
    have hU (q : ℝ × ℝ) : 4 * (t i)^4 * (d i * c i q)^2 = 4 * (t i)^4 * (d i)^2 * (c i q)^2 := by ring
    constructor
    · convert hF.mono (prod_mono hSub Subset.rfl) using 1
      funext q
      dsimp [φ, W, κ, U, E, c, g, sample]
      simp only [add_comm (x i), capRotationMixed, capRotationSeparation]
      rw [show (d i * (scaledRotatedMixed rho (w i) (t i, x i, d i • q.1 + x i) / d i))^2 =
        (d i)^2 * (scaledRotatedMixed rho (w i) (t i, x i, d i • q.1 + x i) / d i)^2 by ring]
      simp only [mul_assoc]
    · convert hW.mono hSub using 1
      funext q
      dsimp [W, U, c, g, sample]
      simp only [add_comm (x i), capRotationMixed, capRotationSeparation]
      rw [show (d i * (scaledRotatedMixed rho (w i) (t i, x i, d i • q + x i) / d i))^2 =
        (d i)^2 * (scaledRotatedMixed rho (w i) (t i, x i, d i • q + x i) / d i)^2 by ring]
      simp only [mul_assoc]
  let J := a + 1 + C₀
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hMargin : ∀ᶠ i in F, 4 * (t i)^2 * (d i)^2 * J ≤ G / 2 := by
    have hh : Tendsto (fun i => 4 * (t i)^2 * (d i)^2 * J) F (𝓝 0) := by
      simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero, zero_mul] using
        (((ht.pow 2).const_mul 4).mul (hd.pow 2)).mul_const J
    exact hh.eventually (Iic_mem_nhds (half_pos hG))
  have hApprox : ∀ᶠ i in F, |(V i (b₂ i) - V i (b₁ i)) / (t i * (d i)^3) - mass i| ≤
      (2 * (d i)^2 * (t i)^2 / G * step i) * M * volume.real (Disk ∩ {q : ℝ × ℝ | q.1 - q.2 ≤ cap i}) := by
    filter_upwards [hNear, hX, hNearAll, hCont, hSupp₁, hSupp₂, hGap, hMargin, hPosB b₂ hb₂,
      he.eventually (Iio_mem_nhds (lt_min hδ (lt_min hδ₀ zero_lt_one))),
      (ht.prodMk_nhds hw).eventually (capAt_admissible hRho)] with
      i hp hX hNearS hCont hs₁ hs₂ hGap hMargin hbBound hSmall hCap
    obtain ⟨ht, hd, hte, hde, hw, hx, hg⟩ := hp
    have hb : b₁ i ≤ b₂ i := hGap.le
    have hSmall' : e i < min δ (min δ₀ 1) := hSmall
    have hδe := hSmall'.trans_le (min_le_left ..)
    have hδ₀e := hSmall'.trans_le ((min_le_right ..).trans (min_le_left ..))
    have he₁ := hSmall'.le.trans ((min_le_right ..).trans (min_le_right ..))
    have hxGeo : 0 < (x i).1 ∧ t i * ((x i).1 + (x i).2) < 1 ∧ 0 < capSep rho (t i, w i, x i) := by
      have hq := (hNearS 0 (Or.inr rfl)).2
      simpa [sample] using hGeo (t i, w i, sample i 0) hq
    have hSupport (b : ℝ) (hb' : b ∈ ({b₁ i, b₂ i} : Set ℝ)) (q : ℝ × ℝ) (β : ℝ)
        (hq : (d i • q + x i, β) ∈ branchDisagreementEvent rho (w i) ((d i)^2 * b) (dir i) (t i)) :
        q ∈ Disk := by
      simp only [mem_insert_iff, mem_singleton_iff] at hb'
      rcases hb' with rfl | rfl
      · exact hCover q ((hs₁ q β hq).le.trans (le_max_left ..))
      · exact hCover q ((hs₂ q β hq).le.trans (le_max_right ..))
    have hBounds (q : ℝ × ℝ) (hq : q ∈ Disk) :
        0 < (sample i q).1 ∧ t i * ((sample i q).1 + (sample i q).2) < 1 ∧
          0 < capSep rho (t i, w i, sample i q) ∧ G / 2 ≤ g i q ∧ W i q ≤ M ∧ b₂ i - E i q ≤ J := by
      have hGeo' := hGeo (t i, w i, sample i q) (hNearS q (Or.inl hq)).2
      have hRates := hRad ht hd hte hde hδe hw hx (hDiskBound q hq) hg 1 ⟨zero_le_one, hB₁⟩
        0 ⟨le_rfl, zero_le_one⟩
      dsimp only at hRates
      simp only [mul_one] at hRates
      have hE := (hDepth ht hd hte hde hδ₀e hw hx (hDiskBound q hq) hg).1
      have hE' : -(C₀ * e i) ≤ E i q := by
        have hS := (abs_le.mp hE).1
        change - (C₀ * e i) ≤ normalizedReferenceExcess rho (w i) (t i, x i, d i • q + x i) / (d i)^2-
          (H * q.1^2 + D * q.2^2) at hS
        have hQ : 0 ≤ H * q.1^2 + D * q.2^2 := by positivity
        dsimp [E, sample]
        rw [add_comm (x i)]
        linarith only [hS, hQ]
      have hBound : b₂ i - E i q ≤ J := by
        dsimp [J]
        linarith only [hbBound.2.2.2, hE', mul_le_of_le_one_right hC₀ he₁]
      exact ⟨hGeo'.1, hGeo'.2.1, hGeo'.2.2, hRates.2.2.2.2.2, hRates.2.2.2.1, hBound⟩
    have hCompare := cutoff_chart_secant_compares_to_shifted_shell hRoot ht hd hH hD hR₀' hM hG hJ hb
      hCap.1 hxGeo.1 hxGeo.2.2 hX.1.1 hMargin hX.2
    dsimp only at hCompare
    have hRaw := hCompare
      (by simpa only [φ, E, κ, U, g, c, sample, add_comm (x i), mul_pow, mul_assoc] using hCont.1)
      (by simpa only [W, U, g, c, sample, add_comm (x i), mul_pow, mul_assoc] using hCont.2)
      hSupport
      (by intro q hq; simpa only [sample, add_comm (x i), g, W, U, c, E, mul_pow, mul_assoc] using hBounds q hq)
    simpa only [V, step, dir, mass, shell, φ, E, κ, W, U, g, c, sample, cap, Disk, ν, add_comm (x i), mul_pow, mul_assoc, mem_inter_iff, mem_ofPred_eq, and_assoc] using hRaw
  let U₀ := A + C + C * (R / (√H * √D))
  let polar (z : ℝ × ℝ) (r : ℝ) := ((r * cos z.1 / √H, r * sin z.1 / √D), z.2)
  let derivF (i : I) (z : ℝ × ℝ) (r : ℝ) := deriv (fun r => φ i (polar z r)) r
  let Wmax := R / (√H * √D) * M
  let Cmix := |2 * D * k| * B + C₀
  let Jface := 2 * Cmix^2 / (G / 2)
  let Kweight := 8 * k / (G * √H)
  let r₀ := √a
  let Crate := (((2 / (2 * r₀)) * (U₀ + Kweight * (2 * U₀ + 1)) +
        (2 * (Kweight * a) / (2 * r₀)^2) * (U₀ + 2 * ((2 * U₀ + 1) / r₀))) * (2 * π) +
        ((2 * Wmax + Kweight * a) / (2 * r₀)) * (3 * π * (√(H + D) * √((L + Jface) / c₀) / (r₀ / 2))))
  have hU₀ : 0 ≤ U₀ := by dsimp [U₀]; positivity
  have hWmax : 0 ≤ Wmax := by dsimp [Wmax]; positivity
  have hJface : 0 ≤ Jface := by dsimp [Jface]; positivity
  have hr₀ : 0 < r₀ := sqrt_pos.mpr ha
  have hCrate : 0 ≤ Crate := by dsimp [Crate, Kweight]; positivity
  have hSmall : ∀ᶠ i in F, (2 * U₀ + 1) * e i ≤ a / 4 ∧ U₀ * e i ≤ r₀ / 2 ∧
      a + (2 * U₀ + 1) * e i ≤ R^2 := by
    have hscale (u : ℝ) : Tendsto (fun i => u * e i) F (𝓝 0) := by
      simpa only [mul_zero] using he.const_mul u
    have hFit : a < R^2 := by
      have hRSq := (sq_lt_sq₀ hr₀.le hR₀').mpr hR
      rwa [sq_sqrt ha.le] at hRSq
    have hFitLimit : Tendsto (fun i => a + (2 * U₀ + 1) * e i) F (𝓝 (a + 0)) :=
      tendsto_const_nhds.add (hscale (2 * U₀ + 1))
    exact ((hscale _).eventually (Iic_mem_nhds (by positivity : 0 < a / 4))).and
      (((hscale U₀).eventually (Iic_mem_nhds (half_pos hr₀))).and
        (hFitLimit.eventually (Iic_mem_nhds (by simpa only [add_zero] using hFit))))
  have hCoeff : ∀ᶠ i in F,
      |mass i / step i - 16 * k * √a / (G * √H)| ≤ Crate * e i := by
    filter_upwards [hNear, hBand, hCont, hcap, hGrowth B, hSmall,
      he.eventually (Iio_mem_nhds (lt_min hδ (lt_min hδ₀ zero_lt_one)))] with
      i h hBand hCont hCap hGrowth hSmall he
    obtain ⟨ht, hd, hte, hde, hw, hx, hg⟩ := h
    have he₀ := ht.le.trans hte
    have hδe := he.trans_le (min_le_left _ _)
    have hδ₀e := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have he₁ := he.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hAU : A * e i ≤ U₀ * e i := mul_le_mul_of_nonneg_right
      (by
        have hTerm : 0 ≤ C * (R / (√H * √D)) := by positivity
        dsimp [U₀]
        linarith only [hC, hTerm]) he₀
    have hApply := normalized_planar_cutoff_shell_rate (m := m i) hH hD hG hk₀.le hd ht hte hc₀
      (add_nonneg hL hJface) hCap hU₀ hWmax hBand.2.2.1 hBand.2.2.2
      (φ i) (derivF i) (W i) hR hSmall.1 hSmall.2.1 hSmall.2.2
      (hBand.1.trans hAU) (hBand.2.1.trans hAU) hCont.1 hCont.2
    change |mass i / step i - 16 * k * √a / (G * √H)| ≤ Crate * e i
    apply hApply
    intro z hz
    have hu : z.2 ∈ Icc (0:ℝ) 1 := hz.2
    let v := uVec z.1
    have hQ : H * v.1^2 + D * v.2^2 = 1 := ellipse_unit z.1 hH hD
    have hV : ‖v‖ ≤ B := hUnitBound v hQ
    have hPolarEq (r : ℝ) : (polar z r).1 = r • v := by
      apply Prod.ext <;> dsimp [polar, v, uVec] <;> ring
    have hMap : MapsTo (fun r => (polar z r).1) (Icc 0 R) Disk := by
      intro r hr
      change (polar z r).1 ∈ Disk
      rw [hPolarEq]
      change H * (r * v.1)^2 + D * (r * v.2)^2 ≤ R^2
      rw [show H * (r * v.1)^2 + D * (r * v.2)^2 = r^2 * (H * v.1^2 + D * v.2^2) by ring, hQ, mul_one]
      exact pow_le_pow_left₀ hr.1 hr.2 2
    have hPolarC : Continuous (fun r => (polar z r).1) := by unfold polar; fun_prop
    have hWC := hCont.2.comp hPolarC.continuousOn hMap
    let jac (r : ℝ) := r / (√H * √D)
    let limitWeight (r : ℝ) := 8 * D * k * r * |sin z.1| / (√D * G)
    refine ⟨(by unfold jac; fun_prop : Continuous jac).continuousOn.mul hWC, ?_, ?_⟩
    · intro r hr
      have hrB : r ∈ Icc 0 B := ⟨hr.1, hr.2.trans hBR⟩
      have hR' := hRad ht hd hte hde hδe hw hx hV hg r hrB z.2 hu
      dsimp only at hR'
      rw [hQ, mul_one, mul_one] at hR'
      have hSample (r : ℝ) : sample i (polar z r).1 = x i + (d i * r) • v := by
        rw [hPolarEq]
        simp [sample, smul_smul]
      have hValue (r : ℝ) : φ i (polar z r) =
          normalizedReferenceExcess rho (w i) (t i, x i, x i + (d i * r) • v) / (d i)^2 -
            (t i)^2 * (2 * (capRotationMixed rho (t i, w i, x i, x i + (d i * r) • v) / d i)^2/
              (√((capRotationSeparation rho (t i, w i, x i, x i + (d i * r) • v))^2+
                4 * (t i)^4 * (d i)^2 * (capRotationMixed rho (t i, w i, x i, x i + (d i * r) • v) / d i)^2)+
                  capRotationSeparation rho (t i, w i, x i, x i + (d i * r) • v))) * (1 - z.2^2) := by
        dsimp only [φ, E, κ, U, c, g]
        rw [hSample]
        rfl
      have hW' (r : ℝ) : W i (polar z r).1 =
          4 * |capRotationMixed rho (t i, w i, x i, x i + (d i * r) • v) / d i|/
            √((capRotationSeparation rho (t i, w i, x i, x i + (d i * r) • v))^2+
              4 * (t i)^4 * (d i)^2 * (capRotationMixed rho (t i, w i, x i, x i + (d i * r) • v) / d i)^2) := by
        dsimp only [W, U, c, g]
        rw [hSample]
        rfl
      obtain ⟨hValueBound, ⟨df, hdf, hdfBound⟩, hW₀, hWM, hWErr, _⟩ := hR'
      have hDer : HasDerivAt (fun r => φ i (polar z r)) df r := hdf.congr_of_eventuallyEq (.of_forall hValue)
      have hDerEq : derivF i z r = df := hDer.deriv
      have hWeak : C * e i ≤ U₀ * e i := by
        dsimp [U₀]
        exact mul_le_mul_of_nonneg_right (by
          have hTerm : 0 ≤ C * (R / (√H * √D)) := by positivity
          linarith only [hA, hTerm]) he₀
      have hJac₀ : 0 ≤ jac r := div_nonneg hr.1 (by positivity)
      have hJacR : jac r ≤ R / (√H * √D) := div_le_div_of_nonneg_right hr.2 (by positivity)
      have hLimitW : 4 * |(2 * D * k) * (r * v.2)| / G = limitWeight r := by
        dsimp [limitWeight, v, uVec]
        rw [abs_mul, abs_mul r, abs_div, abs_of_nonneg hr.1, abs_of_nonneg (sqrt_nonneg D),
          abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * D * k)]
        ring
      rw [← hW' r, hLimitW] at hWErr
      rw [← hW' r] at hW₀ hWM
      change |φ i (polar z r) - r^2| ≤ U₀ * e i ∧ HasDerivAt _ (derivF i z r) r ∧
        |derivF i z r - 2 * r| ≤ U₀ * e i ∧ |jac r * W i (polar z r).1 - (8 * k * |sin z.1| / (G * √H)) * r^2| ≤ U₀ * e i ∧
        |jac r * W i (polar z r).1| ≤ Wmax
      refine ⟨?_, hDerEq.symm ▸ hDer, hDerEq.symm ▸ hdfBound.trans hWeak, ?_,
        ?_⟩
      · rw [hValue]
        exact hValueBound.trans hWeak
      · have hWeightModel :
            (8 * k * |sin z.1| / (G * √H)) * r^2 = jac r * limitWeight r := by
          dsimp [jac, limitWeight]
          field_simp [(sqrt_pos.mpr hD).ne', (sqrt_pos.mpr hH).ne', hG.ne']
          rw [sq_sqrt hD.le]
          change |sin z.1| * r^2 = |sin z.1| * r^2 * D * D⁻¹
          rw [mul_assoc, mul_inv_cancel₀ hD.ne', mul_one]
        rw [hWeightModel, ← mul_sub, abs_mul, abs_of_nonneg hJac₀]
        calc
          _ ≤ (R / (√H * √D)) * (C * e i) := mul_le_mul hJacR hWErr (abs_nonneg _) (by positivity)
          _ ≤ U₀ * e i := by dsimp [U₀]; nlinarith only [mul_nonneg hC he₀, mul_nonneg hA he₀]
      · rw [abs_of_nonneg (mul_nonneg hJac₀ hW₀)]
        exact mul_le_mul hJacR hWM hW₀ (by positivity)
    · intro s hs hCross
      let q := (polar z s).1
      have hqs : q ∈ Disk := hMap (show s ∈ Icc 0 R from ⟨(half_pos hr₀).le.trans hs.1, hs.2⟩)
      have hqB := hDiskBound q hqs
      have hEq : q.1 - q.2 = cap i := by
        change s * cos z.1 / √H - s * sin z.1 / √D = _
        change _ = ((x i).2 - (x i).1) / d i
        rw [← hCross]
        change s * cos z.1 / √H - s * sin z.1 / √D = s * (cos z.1 / √H - sin z.1 / √D)
        ring
      have hCoerce := hGrowth q hqB hEq
      have hTable := hDepth ht hd hte hde hδ₀e hw hx hqB hg
      have hMixed : |c i q| ≤ Cmix := by
        have hMixed' : |c i q - 2 * D * k * q.2| ≤ C₀ * e i := by
          simpa only [c, sample, add_comm (x i)] using hTable.2.1
        have hq₂ : |q.2| ≤ B := (by simpa only [Real.norm_eq_abs] using norm_snd_le q : |q.2| ≤ ‖q‖).trans hqB
        calc
          _ ≤ |c i q - 2 * D * k * q.2| + |2 * D * k * q.2| := by
            simpa only [sub_add_cancel] using abs_add_le (c i q - 2 * D * k * q.2) (2 * D * k * q.2)
          _ ≤ C₀ * 1 + |2 * D * k| * B := add_le_add
            (hMixed'.trans (mul_le_mul_of_nonneg_left he₁ hC₀))
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq₂ (abs_nonneg _))
          _ = Cmix := by dsimp [Cmix]; ring
      have hSep : G / 2 ≤ g i q := by
        have h := hRad ht hd hte hde hδe hw hx hqB hg 1 ⟨zero_le_one, hB₁⟩
          0 ⟨le_rfl, zero_le_one⟩
        simpa only [g, sample, capRotationSeparation, mul_one] using h.2.2.2.2.2
      have hκ : κ i q ≤ Jface := by
        have hU : 0 ≤ U i q := sqrt_nonneg _
        have hG' : 0 < G / 2 := half_pos hG
        change 2 * (c i q)^2 / (U i q + g i q) ≤ 2 * Cmix^2 / (G / 2)
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hMixed.trans (le_abs_self Cmix))) (by norm_num))
          hG' (by linarith only [hU, hSep])
      have hFactor : 0 ≤ 1 - z.2^2 := by nlinarith only [hu.1, hu.2, mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
      have hOffset : κ i q * (1 - z.2^2) ≤ Jface := by
        calc
          _ ≤ Jface * (1 - z.2^2) := mul_le_mul_of_nonneg_right hκ hFactor
          _ ≤ Jface := by nlinarith only [mul_nonneg hJface (sq_nonneg z.2)]
      have hOffset' := mul_le_mul_of_nonneg_left hOffset (sq_nonneg (t i))
      change c₀ * (((x i).1 + d i * q.1 - m i) / d i)^2 ≤
        φ i (polar z s) - normalizedReferenceExcess rho (w i) (t i, x i, (m i, m i)) / (d i)^2 +
          Jface * (t i)^2
      rw [sub_div (normalizedReferenceExcess rho (w i) (t i, x i, x i + d i • q))] at hCoerce
      change _ ≤ E i q - _ at hCoerce
      dsimp only [φ]
      change _ ≤ E i q - (t i)^2 * κ i q * (1 - z.2^2) - _ + _
      linarith only [hCoerce, hOffset',
        show (t i)^2 * (κ i q * (1 - z.2^2)) = (t i)^2 * κ i q * (1 - z.2^2) by ring,
        show (t i)^2 * Jface = Jface * (t i)^2 by ring]
  let answer (i : I) := (V i (b₂ i) - V i (b₁ i)) / (t i * (d i)^3 * (b₂ i - b₁ i))
  let Vol := volume.real (Metric.closedBall (0 : ℝ × ℝ) B)
  let Err := 2 / G * M * Vol
  have hErr₀ : 0 ≤ Err := by dsimp [Err, Vol]; positivity
  have hDiff : ∀ᶠ i in F, |answer i - mass i / step i| ≤ Err * (d i)^2 * (t i)^2 := by
    filter_upwards [hApprox, hGap] with i hApprox hGap
    have hVol : volume.real (Disk ∩ {q : ℝ × ℝ | q.1 - q.2 ≤ cap i}) ≤ Vol := by
      exact measureReal_mono (fun q hq => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hDiskBound q hq.1) (isCompact_closedBall _ _).measure_lt_top.ne
    have hT : 0 < step i := sub_pos.mpr hGap
    have hAnswer : answer i = ((V i (b₂ i) - V i (b₁ i)) / (t i * (d i)^3)) / step i := by
      dsimp [answer, step]
      rw [div_div]
    rw [hAnswer, ← sub_div, abs_div, abs_of_pos hT]
    apply (div_le_iff₀ hT).mpr
    apply hApprox.trans
    have h := mul_le_mul_of_nonneg_left hVol (show 0 ≤ (2 * (d i)^2 * (t i)^2 / G * step i) * M by positivity)
    refine h.trans_eq ?_
    dsimp [Err, step]
    ring
  refine ⟨Err + Crate, add_nonneg hErr₀ hCrate, ?_⟩
  filter_upwards [hNear, hDiff, hCoeff, he.eventually (Iic_mem_nhds zero_lt_one)] with
    i hNear hDiff hCoeff hi
  have he₀ := hNear.1.le.trans hNear.2.2.1
  have hd := hNear.2.1.le
  have ht := hNear.1.le
  have hd₁ := hNear.2.2.2.1.trans hi
  have ht₁ := hNear.2.2.1.trans hi
  have hdt : (d i)^2 * (t i)^2 ≤ e i := by
    calc
      _ ≤ 1 * (t i)^2 := mul_le_mul_of_nonneg_right
        (by simpa only [one_pow] using pow_le_pow_left₀ hd hd₁ 2) (sq_nonneg _)
      _ ≤ _ := by rw [one_mul]; nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht₁), hNear.2.2.1]
  change |answer i - 16 * k * √a / (G * √H)| ≤ (Err + Crate) * e i
  calc
    _ ≤ |answer i - mass i / step i| +
        |mass i / step i - 16 * k * √a / (G * √H)| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (answer i - mass i / step i) (mass i / step i - 16 * k * √a / (G * √H))
    _ ≤ (Err + Crate) * e i := by
      rw [add_mul]
      apply add_le_add (hDiff.trans ?_) hCoeff
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hdt hErr₀


/-- A uniform linear error bound for the secants of the whole signed chart.
Both strict cutoffs use the same attaining reference and its face minimum. -/
theorem moving_cap_fixed_reference_uniform_secant_rate :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H * D / (H + D)
    let G := jointSeparation rho (0, k, k)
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
      ∀ L : ℝ, 0 < L → ∃ C > 0, ∃ δ > 0, δ ≤ T ∧
        ∀ t w : ℝ, 0 < t → t < δ → |w - k| < δ → W t < w →
        ∀ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) →
          let d := w - W t
          let E (r : ℝ) := normalizedReferenceExcess rho w (t, scaledDepth t y.1, (r, r))
          ∀ m ∈ Icc (k - R) (k + R), IsMinOn E (Icc (k - R) (k + R)) m →
            let V (ell : ℝ) :=
              let gate := contactSamples (energy (t, w)) y.2
                (Q (t, w) + t^2 * E m + t^4 * d^2 * ell)
              let P := branchGate t (fun β => arcsin (t * β)) gate
              let N := branchGate t (fun β => π - arcsin (t * β)) gate
              volume.real (P ∆ N)
            ∀ ell₁ ∈ Icc (-L) L, ∀ ell₂ ∈ Icc (-L) L, ell₁ ≠ ell₂ →
              |(V ell₂ - V ell₁) / (t^3 * d^3 * (ell₂ - ell₁)) -
                16 * k * √a / (G * √H)| ≤ C * (t + |w - k|) := by
  intro readH rho hRoot k H D a G energy Q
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
  let I := (ℝ × ℝ) × Y × ℝ × ℝ × ℝ
  let p (i : I) := i.1
  let t (i : I) := (p i).1
  let w (i : I) := (p i).2
  let y (i : I) := i.2.1
  let m (i : I) := i.2.2.1
  let l₁ (i : I) := i.2.2.2.1
  let l₂ (i : I) := i.2.2.2.2
  let x (i : I) := scaledDepth (t i) (y i).1
  let d (i : I) := w i - W (t i)
  let e (i : I) := t i + d i + |w i - k|
  let Interval := Icc (k - R) (k + R)
  let E (i : I) (r : ℝ) := normalizedReferenceExcess rho (w i) (t i, x i, (r, r))
  let attains (i : I) := y i ∈ cappedUnitDirections ∧ contactHessian rho (p i) (y i) = contactInfimum rho (p i)
  let S : Set I := {i | 0 < t i ∧ 0 < d i ∧ attains i ∧ m i ∈ Interval ∧ IsMinOn (E i) Interval (m i) ∧
    l₁ i ∈ Icc (-L) L ∧ l₂ i ∈ Icc (-L) L ∧ l₁ i < l₂ i}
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
  have hBand : ∀ᶠ i in F, |b (l₁ i) i - a| ≤ (K + L) * e i ∧
      |b (l₂ i) i - a| ≤ (K + L) * e i ∧ b (l₁ i) i < b (l₂ i) i ∧
      b (l₂ i) i - E i (m i) / (d i)^2 ≤ L * (t i)^2 := by
    filter_upwards [hS, hB l₁ (hS.mono fun _ h => h.2.2.2.2.2.1),
      hB l₂ (hS.mono fun _ h => h.2.2.2.2.2.2.1)] with i hi h₁ h₂
    refine ⟨h₁, h₂, ?_, ?_⟩
    · dsimp only [b]
      exact add_lt_add_right (mul_lt_mul_of_pos_left hi.2.2.2.2.2.2.2 (sq_pos_of_pos hi.1)) _
    · dsimp only [b]
      rw [add_sub_cancel_left, mul_comm L]
      exact mul_le_mul_of_nonneg_left hi.2.2.2.2.2.2.1.2 (sq_nonneg _)
  have hM : Tendsto m F (𝓝 k) := by
    let center (i : I) := (H * (x i).1 + D * (x i).2) / (H + D)
    have hH : 0 < H := by dsimp [H]; positivity
    have hD : 0 < D := by obtain ⟨_, _, _, hD, _, _⟩ := moving_stationary_branch hRoot (k := k) rfl; exact hD
    have hCenter : Tendsto center F (𝓝 k) := by
      have h := (((continuous_fst.tendsto (k,k)).comp hClose).const_mul H).add
        (((continuous_snd.tendsto (k,k)).comp hClose).const_mul D)
      convert h.div_const (H + D) using 1
      dsimp
      field_simp [(add_pos hH hD).ne']
    have hDiff : Tendsto (fun i => m i - center i) F (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      apply squeeze_zero' (g := fun i => K * (t i + |w i - k|) * d i)
        (.of_forall fun _ => norm_nonneg _)
      · exact hLocal.mono fun _ hi => by simpa only [sub_zero, Real.norm_eq_abs] using hi.2.2.2.2.2.2
      · simpa only [mul_zero] using (hBase.const_mul K).mul hd
    simpa only [sub_add_cancel, zero_add] using hDiff.add hCenter
  obtain ⟨c₀, S₀, hc₀, hS₀, hFace⟩ := reference_face_local_growth hRoot (k := k) rfl
  have hGrowth (B : ℝ) : ∀ᶠ i in F, ∀ q : ℝ × ℝ, ‖q‖ ≤ B →
      q.1 - q.2 = ((x i).2 - (x i).1) / d i →
      c₀ * (((x i).1 + d i * q.1 - m i) / d i)^2 ≤
        (normalizedReferenceExcess rho (w i) (t i, x i, x i + d i • q) - E i (m i)) / (d i)^2 := by
    have hRadius : ∀ᶠ i in F, (K + max 0 B) * e i < S₀ := by
      have h := he.const_mul (K + max 0 B)
      rw [mul_zero] at h
      exact h.eventually (Iio_mem_nhds hS₀)
    have hCloseBound : ∀ᶠ i in F, ‖x i - (k, k)‖ ≤ S₀ := by
      have h := (tendsto_iff_norm_sub_tendsto_zero.mp hClose)
      exact h.eventually (Iic_mem_nhds hS₀)
    have hWeightBound : ∀ᶠ i in F, |w i - k| ≤ S₀ := by
      have h : Tendsto (fun i => |w i - k|) F (𝓝 0) := by simpa only [sub_self, abs_zero] using (hw.sub_const k).abs
      exact h.eventually (Iic_mem_nhds hS₀)
    have hmNear : ∀ᶠ i in F, m i ∈ Ioo (k - S₀) (k + S₀) :=
      hM.eventually (Ioo_mem_nhds (by linarith only [hS₀]) (by linarith only [hS₀]))
    filter_upwards [hS, hLocal, hmNear,
      hCloseBound, hWeightBound, ht.eventually (Iic_mem_nhds hS₀), hRadius] with
      i hi loc hm hx hw ht hRadius q hq hCross
    have hd := hi.2.1
    have hte : t i + |w i - k| ≤ e i := by dsimp [e]; linarith only [hd]
    have hde : d i ≤ e i := by dsimp [e]; linarith only [hi.1, abs_nonneg (w i - k)]
    have hq₁ : |q.1| ≤ max 0 B :=
      ((show |q.1| ≤ ‖q‖ by simpa only [Real.norm_eq_abs] using norm_fst_le q).trans hq).trans (le_max_right ..)
    let r := (x i).1 + d i * q.1
    have hr : r ∈ Icc (k - S₀) (k + S₀) := by
      have h₁ : |(x i).1 - k| ≤ K * e i :=
        ((show |(x i).1 - k| ≤ ‖x i - (k,k)‖ by
          simpa only [Real.norm_eq_abs, Prod.fst_sub] using norm_fst_le (x i - (k,k))).trans loc.2.1).trans
          (mul_le_mul_of_nonneg_left hte hK)
      have h₂ : |d i * q.1| ≤ max 0 B * e i := by
        rw [abs_mul, abs_of_pos hd]
        simpa only [mul_comm] using
          (mul_le_mul hde hq₁ (abs_nonneg _) (add_nonneg (add_nonneg hi.1.le hd.le) (abs_nonneg _)))
      have hSum : |r - k| ≤ (K + max 0 B) * e i := by
        rw [show r-k = ((x i).1-k) + d i * q.1 by dsimp [r]; ring, add_mul]
        exact (abs_add_le ..).trans (add_le_add h₁ h₂)
      obtain ⟨hlo,hhi⟩ := abs_le.mp (hSum.trans hRadius.le)
      exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
    have hLocalMin : IsLocalMin (E i) (m i) :=
      hi.2.2.2.2.1.isLocalMin (Icc_mem_nhds loc.2.2.2.2.2.1.1 loc.2.2.2.2.2.1.2)
    have hGrow := hFace (t i) (w i) (x i) (m i) (by simpa only [abs_of_pos hi.1] using ht)
      hw hx hm hLocalMin r hr
    have hEq : x i + d i • q = (r,r) := by
      have hMul := congrArg (fun a : ℝ => d i * a) hCross
      rw [mul_div_cancel₀ _ hd.ne'] at hMul
      apply Prod.ext
      · rfl
      · change (x i).2 + d i * q.2 = r
        dsimp only [r]
        linarith only [hMul, mul_sub (d i) q.1 q.2]
    rw [hEq, div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (sq_pos_of_pos hd)]
    exact hGrow
  obtain ⟨Lip, U, hU, hLip⟩ := (hW.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  have hEscale : ∀ᶠ i in F, e i ≤ (2 + (Lip : ℝ)) * (t i + |w i - k|) := by
    filter_upwards [hS, ht.eventually hU] with i hi hp
    have hWbound := hLip.dist_le_mul (t i) hp 0 (mem_of_mem_nhds hU)
    rw [Real.dist_eq, Real.dist_eq, hW₀, sub_zero, abs_of_pos hi.1] at hWbound
    have hD : |w i - W (t i)| ≤ |w i - k| + (Lip : ℝ) * t i := by
      have h := abs_sub_le (w i) k (W (t i))
      rw [abs_sub_comm k (W (t i))] at h
      exact h.trans (add_le_add_right hWbound _)
    have hD' : d i ≤ |w i - k| + (Lip : ℝ) * t i := (le_abs_self _).trans hD
    dsimp [e]
    nlinarith only [hi.1.le, abs_nonneg (w i - k), hD', mul_nonneg (show 0 ≤ (Lip : ℝ) by positivity) (abs_nonneg (w i - k))]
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
  let v (i : I) := (V (l₂ i) i - V (l₁ i) i) /
    ((t i)^3 * (d i)^3 * (l₂ i - l₁ i))
  let c := 16 * k * √a / (G * √H)
  have hCapLower : ∀ᶠ i in F, 1 / 2 ≤ ((x i).2 - (x i).1) / d i :=
    hCapRatio.eventually (Ici_mem_nhds (by norm_num))
  obtain ⟨C₀, hC₀, hModel⟩ := actual_cutoff_secant_rate_on_filter hRoot (k := k) rfl
    hL.le (add_nonneg hK hL.le) hc₀ (hK.trans (le_max_right ..)) he
    hNear hCanonical hCapLower hBand hGrowth
  let C := (C₀ + 1) * (2 + (Lip : ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  have hRate : ∀ᶠ i in F, |v i - c| ≤ C * (t i + |w i - k|) := by
    filter_upwards [hS, hModel, hEscale] with i hi hModel hScale
    have hEq : v i = (V (l₂ i) i - V (l₁ i) i) /
        (t i * (d i)^3 * (b (l₂ i) i - b (l₁ i) i)) := by
      dsimp only [v, b]
      congr 1
      ring
    rw [hEq]
    change _ ≤ _
    have hBase : 0 ≤ t i + |w i - k| := add_nonneg hi.1.le (abs_nonneg _)
    exact hModel.trans ((mul_le_mul_of_nonneg_left hScale hC₀).trans (by
      dsimp [C]
      nlinarith only [mul_nonneg (show 0 ≤ 2 + (Lip : ℝ) by positivity) hBase]))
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
  have hResult : ∀ᶠ i in F, |v i - c| ≤ C * (t i + |w i - k|) ∧
      (∀ ell, V ell i =
        let gate := contactSamples (contactHessian rho (p i)) (y i).2
          (contactInfimum rho (p i) + (t i)^2 * E i (m i) + (t i)^4 * (d i)^2 * ell)
        volume.real
          (branchGate (t i) (fun β => arcsin (t i * β)) gate ∆
            branchGate (t i) (fun β => π - arcsin (t i * β)) gate)) :=
    hRate.and hAgree
  have hPredicate := (Filter.eventually_comap.mp (Filter.eventually_inf_principal.mp hResult))
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hPredicate
  refine ⟨C, hC, min T r, lt_min hT hr, min_le_left .., ?_⟩
  intro t₀ w₀ ht₀ htt hw₀ hAbove y₀ hy₀ hyQ d₀ E₀ m₀ hm₀ hMin V₀
  have hp₀ : (t₀, w₀) ∈ Metric.ball ((0, k) : ℝ × ℝ) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht₀]
    exact ⟨htt.trans_le (min_le_right ..), hw₀.trans_le (min_le_right ..)⟩
  have ordered (u v₀ : ℝ) (hu : u ∈ Icc (-L) L) (hv : v₀ ∈ Icc (-L) L) (h : u < v₀) :
      |(V₀ v₀ - V₀ u) / (t₀^3 * d₀^3 * (v₀ - u)) - c| ≤ C * (t₀ + |w₀ - k|) := by
    let i : I := ((t₀, w₀), y₀, m₀, u, v₀)
    have hi : i ∈ S := ⟨ht₀, sub_pos.mpr hAbove, ⟨hy₀, hyQ⟩, hm₀, hMin, hu, hv, h⟩
    obtain ⟨hLimit, hEq⟩ := hBall (t₀, w₀) hp₀ i rfl hi
    dsimp only [v, l₁, l₂, i] at hLimit
    rw [hEq u, hEq v₀] at hLimit
    exact hLimit
  intro ell₁ h₁ ell₂ h₂ hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered ell₁ ell₂ h₁ h₂ h
  · convert ordered ell₂ ell₁ h₂ h₁ h using 3
    rw [show V₀ ell₂ - V₀ ell₁ = -(V₀ ell₁ - V₀ ell₂) by ring,
      show t₀^3 * d₀^3 * (ell₂ - ell₁) = -(t₀^3 * d₀^3 * (ell₁ - ell₂)) by ring,
      neg_div_neg_eq]

/-- The two cutoffs share an attaining reference and its face minimum. -/
theorem moving_cap_fixed_reference_uniform_secant :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H * D / (H + D)
    let G := jointSeparation rho (0, k, k)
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
      ∀ L η : ℝ, 0 < L → 0 < η → ∃ δ > 0, δ ≤ T ∧
        ∀ t w : ℝ, 0 < t → t < δ → |w - k| < δ → W t < w →
        ∀ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) →
          let d := w - W t
          let E (r : ℝ) := normalizedReferenceExcess rho w (t, scaledDepth t y.1, (r, r))
          ∀ m ∈ Icc (k - R) (k + R), IsMinOn E (Icc (k - R) (k + R)) m →
            let V (ell : ℝ) :=
              let gate := contactSamples (energy (t, w)) y.2
                (Q (t, w) + t^2 * E m + t^4 * d^2 * ell)
              let P := branchGate t (fun β => arcsin (t * β)) gate
              let N := branchGate t (fun β => π - arcsin (t * β)) gate
              volume.real (P ∆ N)
            ∀ ell₁ ∈ Icc (-L) L, ∀ ell₂ ∈ Icc (-L) L, ell₁ ≠ ell₂ →
              |(V ell₂ - V ell₁) / (t^3 * d^3 * (ell₂ - ell₁)) -
                16 * k * √a / (G * √H)| < η := by
  intro readH rho hRoot k H D a G energy Q
  obtain ⟨W, R, T, hW₀, hW, hR, hT, hRef, hRate⟩ :=
    moving_cap_fixed_reference_uniform_secant_rate hRoot
  refine ⟨W, R, T, hW₀, hW, hR, hT, hRef, ?_⟩
  intro L η hL hη
  obtain ⟨C, hC, δ, hδ, hδT, hRate⟩ := hRate L hL
  let ε := min δ (η / (2 * C))
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hεδ : ε ≤ δ := min_le_left _ _
  refine ⟨ε, hε, hεδ.trans hδT, ?_⟩
  intro t w ht hte hwe hAbove y hy hyQ d E m hm hMin V ell₁ h₁ ell₂ h₂ hne
  have h := hRate t w ht (hte.trans_le hεδ) (hwe.trans_le hεδ) hAbove y hy hyQ m hm hMin
    ell₁ h₁ ell₂ h₂ hne
  refine h.trans_lt ?_
  have hε' : ε ≤ η / (2 * C) := min_le_right _ _
  have hBound := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hε'
  calc
    C * (t + |w-k|) < C * (ε + ε) := mul_lt_mul_of_pos_left (add_lt_add hte hwe) hC
    _ = ε * (2 * C) := by ring
    _ ≤ η := hBound

/-- The two cutoffs share an attaining reference and its face minimum. -/
theorem moving_cap_fixed_reference_cutoff_response :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H * D / (H + D)
    let G := jointSeparation rho (0, k, k)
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
      ∀ ell₁ ell₂ η : ℝ, 0 < η → ∃ δ > 0, δ ≤ T ∧
        ∀ t w : ℝ, 0 < t → t < δ → |w - k| < δ → W t < w →
        ∀ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) →
          let d := w - W t
          let E (r : ℝ) := normalizedReferenceExcess rho w (t, scaledDepth t y.1, (r, r))
          ∀ m ∈ Icc (k - R) (k + R), IsMinOn E (Icc (k - R) (k + R)) m →
            let V (ell : ℝ) :=
              let gate := contactSamples (energy (t, w)) y.2
                (Q (t, w) + t^2 * E m + t^4 * d^2 * ell)
              let P := branchGate t (fun β => arcsin (t * β)) gate
              let N := branchGate t (fun β => π - arcsin (t * β)) gate
              volume.real (P ∆ N)
            |(V ell₂ - V ell₁) / (t^3 * d^3) - (16 * k * √a / (G * √H)) * (ell₂ - ell₁)| < η := by
  intro readH rho hRoot k H D a G energy Q
  obtain ⟨W, R, T, hW₀, hW, hR, hT, hWindows, hRate⟩ :=
    moving_cap_fixed_reference_uniform_secant hRoot
  refine ⟨W, R, T, hW₀, hW, hR, hT, hWindows, ?_⟩
  intro ell₁ ell₂ η hη
  let L := 1 + max |ell₁| |ell₂|
  let scale := max 1 |ell₂ - ell₁|
  have hL : 0 < L := by dsimp [L]; positivity
  have hScale : 0 < scale := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨δ, hδ, hδT, hδRate⟩ := hRate L (η / scale) hL (div_pos hη hScale)
  refine ⟨δ, hδ, hδT, ?_⟩
  intro t w ht htδ hw hAbove y hy hyQ d E m hm hMin V
  by_cases hEq : ell₁ = ell₂
  · simpa [hEq] using hη
  have h₁ : ell₁ ∈ Icc (-L) L := abs_le.mp ((le_max_left ..).trans (by dsimp [L]; linarith))
  have h₂ : ell₂ ∈ Icc (-L) L := abs_le.mp ((le_max_right ..).trans (by dsimp [L]; linarith))
  have h := hδRate t w ht htδ hw hAbove y hy hyQ m hm hMin ell₁ h₁ ell₂ h₂ hEq
  change |(V ell₂ - V ell₁) / (t^3 * d^3 * (ell₂ - ell₁)) - 16 * k * √a / (G * √H)| < η / scale at h
  let dv := V ell₂ - V ell₁
  let gap := ell₂ - ell₁
  let N := t^3 * d^3
  let c := 16 * k * √a / (G * √H)
  change |dv / (N * gap) - c| < η / scale at h
  change |dv / N - c * gap| < η
  have hGap : gap ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
  have hCancel : (dv / (N * gap) - c) * gap = dv / N - c * gap := by
    rw [sub_mul, ← div_div, div_mul_cancel₀ _ hGap]
  rw [← hCancel, abs_mul]
  calc
    _ < η / scale * |gap| := mul_lt_mul_of_pos_right h (abs_pos.mpr hGap)
    _ ≤ η / scale * scale := mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
    _ = η := div_mul_cancel₀ _ hScale.ne'


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FixedReference
