/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Shared near-contact depth chart and face growth estimates. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartRates
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow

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


theorem reference_face_growth_on_filter
    {I : Type*} {F : Filter I} {rho k K : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hK : 0 ≤ K) {t w d m : I → ℝ} {x : I → ℝ × ℝ}
    (ht : Tendsto t F (𝓝 0)) (hw : Tendsto w F (𝓝 k)) (hd : Tendsto d F (𝓝 0))
    (hPositive : ∀ᶠ i in F, 0 < t i ∧ 0 < d i)
    (hClose : Tendsto x F (𝓝 (k,k)))
    (hXbound : ∀ᶠ i in F, ‖x i-(k,k)‖ ≤ K*(t i+|w i-k|)) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let E (i : I) (r : ℝ) := normalizedReferenceExcess rho (w i) (t i,x i,(r,r))
    (∀ᶠ i in F, |m i-(H*(x i).1+D*(x i).2)/(H+D)| ≤ K*(t i+|w i-k|)*d i) →
    (∀ᶠ i in F, IsLocalMin (E i) (m i)) →
    ∃ c₀ > 0, ∀ B : ℝ, ∀ᶠ i in F, ∀ q : ℝ × ℝ, ‖q‖ ≤ B →
      q.1-q.2 = ((x i).2-(x i).1)/d i →
      c₀*(((x i).1+d i*q.1-m i)/d i)^2 ≤
        (normalizedReferenceExcess rho (w i) (t i,x i,x i+d i • q)-E i (m i))/(d i)^2 := by
  intro H D E hLocation hMinimum
  let e (i : I) := t i+d i+|w i-k|
  have hBase : Tendsto (fun i => t i+|w i-k|) F (𝓝 0) := by
    simpa only [sub_self,abs_zero,add_zero] using ht.add (hw.sub_const k).abs
  have he : Tendsto e F (𝓝 0) := by
    simpa only [sub_self,abs_zero,add_zero] using (ht.add hd).add (hw.sub_const k).abs
  have hM : Tendsto m F (𝓝 k) := by
    let center (i : I) := (H * (x i).1 + D * (x i).2) / (H + D)
    obtain ⟨_, hAnchor, _, hD, _, _⟩ := moving_stationary_branch hRoot hk
    have hH : 0 < H := by dsimp [H]; positivity
    have hCenter : Tendsto center F (𝓝 k) := by
      have h := (((continuous_fst.tendsto (k,k)).comp hClose).const_mul H).add
        (((continuous_snd.tendsto (k,k)).comp hClose).const_mul D)
      have hValue : (H*k+D*k)/(H+D) = k := by
        rw [← add_mul, mul_comm (H+D), mul_div_cancel_right₀ _ (add_pos hH hD).ne']
      simpa only [center, Function.comp_apply, hValue]
        using h.div_const (H+D)
    have hDiff : Tendsto (fun i => m i - center i) F (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      apply squeeze_zero' (g := fun i => K * (t i + |w i - k|) * d i)
        (.of_forall fun _ => norm_nonneg _)
      · exact hLocation.mono fun _ hi => by simpa only [sub_zero, Real.norm_eq_abs, center] using hi
      · simpa only [mul_zero] using (hBase.const_mul K).mul hd
    simpa only [sub_add_cancel, zero_add] using hDiff.add hCenter
  obtain ⟨c₀, S₀, hc₀, hS₀, hFace⟩ := reference_face_local_growth hRoot hk
  refine ⟨c₀, hc₀, ?_⟩
  intro B
  change ∀ᶠ i in F, ∀ q : ℝ × ℝ, ‖q‖ ≤ B →
      q.1 - q.2 = ((x i).2 - (x i).1) / d i →
      c₀ * (((x i).1 + d i * q.1 - m i) / d i)^2 ≤
        (normalizedReferenceExcess rho (w i) (t i, x i, x i + d i • q) - E i (m i)) / (d i)^2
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
  filter_upwards [hPositive, hXbound, hMinimum, hmNear,
    hCloseBound, hWeightBound, ht.eventually (Iic_mem_nhds hS₀), hRadius] with
    i hi hX hLocalMin hm hx hw ht hRadius q hq hCross
  have hd := hi.2
  have hte : t i + |w i - k| ≤ e i := by dsimp [e]; linarith only [hd]
  have hde : d i ≤ e i := by dsimp [e]; linarith only [hi.1, abs_nonneg (w i - k)]
  have hq₁ : |q.1| ≤ max 0 B :=
    ((show |q.1| ≤ ‖q‖ by simpa only [Real.norm_eq_abs] using norm_fst_le q).trans hq).trans (le_max_right ..)
  let r := (x i).1 + d i * q.1
  have hr : r ∈ Icc (k - S₀) (k + S₀) := by
    have h₁ : |(x i).1 - k| ≤ K * e i :=
      ((show |(x i).1 - k| ≤ ‖x i - (k,k)‖ by
        simpa only [Real.norm_eq_abs, Prod.fst_sub] using norm_fst_le (x i - (k,k))).trans hX).trans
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

theorem cutoff_chart_near_base
    {I : Type*} {F : Filter I} {rho k K B : ℝ} {Disk : Set (ℝ × ℝ)}
    (hRho : rho ∈ Ioo 0 1) (hk₀ : 0 < k)
    (hG : 0 < jointSeparation rho (0,k,k))
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hDiskBound : ∀ q ∈ Disk, ‖q‖ ≤ B)
    {t w d e : I → ℝ} {x : I → ℝ × ℝ}
    (he : Tendsto e F (𝓝 0))
    (hNear : ∀ᶠ i in F, 0 < t i ∧ 0 < d i ∧ t i ≤ e i ∧ d i ≤ e i ∧
      |w i-k| ≤ K*e i ∧ ‖x i-(k,k)‖ ≤ K*e i) :
    ∀ᶠ i in F,
      let sample (q : ℝ × ℝ) := x i + d i • q
      let E (q : ℝ × ℝ) := normalizedReferenceExcess rho (w i) (t i,x i,sample q)/(d i)^2
      let c (q : ℝ × ℝ) := scaledRotatedMixed rho (w i) (t i,x i,sample q)/d i
      let g (q : ℝ × ℝ) := rotatedSeparation rho (w i) (t i,x i,sample q)
      let U (q : ℝ × ℝ) := √((g q)^2 + 4*(t i)^4*(d i)^2*(c q)^2)
      let weight (q : ℝ × ℝ) := 4*|c q|/U q
      let shifted (z : (ℝ × ℝ) × ℝ) :=
        E z.1 - (t i)^2*(2*(c z.1)^2/(U z.1+g z.1))*(1-z.2^2)
      (∀ q ∈ Disk ∪ {0}, 0 < (sample q).1 ∧
        t i*((sample q).1+(sample q).2) < 1 ∧ 0 < capSep rho (t i,w i,sample q)) ∧
      ContinuousOn shifted (Disk ×ˢ univ) ∧ ContinuousOn weight Disk := by
  let sample (i : I) (q : ℝ × ℝ) := x i + d i • q
  let E (i : I) (q : ℝ × ℝ) := normalizedReferenceExcess rho (w i) (t i,x i,sample i q)/(d i)^2
  let c (i : I) (q : ℝ × ℝ) := scaledRotatedMixed rho (w i) (t i,x i,sample i q)/d i
  let g (i : I) (q : ℝ × ℝ) := rotatedSeparation rho (w i) (t i,x i,sample i q)
  let U (i : I) (q : ℝ × ℝ) := √((g i q)^2 + 4*(t i)^4*(d i)^2*(c i q)^2)
  let W (i : I) (q : ℝ × ℝ) := 4*|c i q|/U i q
  let κ (i : I) (q : ℝ × ℝ) := 2*(c i q)^2/(U i q+g i q)
  let φ (i : I) (z : (ℝ × ℝ) × ℝ) :=
    E i z.1 - (t i)^2*κ i z.1*(1-z.2^2)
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
        _ ≤ K * e i + e i * B := add_le_add hi.2.2.2.2.2 hDs
        _ = _ := by ring
    have hf : (K + B) * e i ≤ K₁ * e i := by dsimp [K₁]; nlinarith only [he₀]
    have hw₀ : |w i - k| ≤ K₁ * e i := hi.2.2.2.2.1.trans
      (mul_le_mul_of_nonneg_right (by dsimp [K₁]; linarith only [hB]) he₀)
    have hx₀ : ‖x i - (k, k)‖ ≤ K₁ * e i := hi.2.2.2.2.2.trans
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
  refine hNearAll.mono fun i hi => ⟨?_, ?_⟩
  · exact fun q hq => hGeo _ (hi q hq).2
  · obtain ⟨_, hF, hW⟩ := hContinuous (t := t i) (w := w i) (d := d i) (x := x i)
    have hSub : Disk ⊆ (fun q => (t i, w i, x i, d i • q + x i)) ⁻¹'
        Metric.ball ((0, k, (k, k), (k, k)) : CapRotation) δ₁ := by
      intro q hq
      simpa [sample, add_comm] using (hi q (Or.inl hq)).1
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

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.ChartWindow
