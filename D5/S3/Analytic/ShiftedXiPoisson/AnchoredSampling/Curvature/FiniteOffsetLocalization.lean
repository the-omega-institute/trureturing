/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteOffsetLocalization
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteOffsetLocalization
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Scaled depth localization of near-minimizing actual Hessian samples at finite cap offsets. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ModelComparison

/-! Localization of near-minimizers of the actual moving-cap Hessian. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteOffsetLocalization

open Set Filter Topology
open FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap MovingCapWeakGap

private theorem radial_projection_gap {w y r : ℝ} (hr : y ≤ r) :
    (r-max w y)^2 ≤ (r-w)^2-(max 0 (y-w))^2 := by
  rcases le_total w y with hwy | hyw
  · rw [max_eq_right hwy, max_eq_right (sub_nonneg.mpr hwy)]
    have hCross := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hwy)
    nlinarith only [hCross]
  · rw [max_eq_left hyw, max_eq_left (sub_nonpos.mpr hyw),zero_pow (by decide : (2 : ℕ) ≠ 0),
      sub_zero]

private theorem profile_localization {ι : Type*} {l : Filter ι}
    {A b D w z : ℝ} (hA : 0 < A) (hD : 0 < D)
    {y r : ι → ℝ} (hy : ∀ᶠ i in l, 0 < y i) (hr : ∀ᶠ i in l, y i ≤ r i)
    (hMin : ∀ v > 0, A*(v-z)^2 ≤
      (A*v^2+b/v^3+D*(max 0 (v-w))^2) -
      (A*z^2+b/z^3+D*(max 0 (z-w))^2))
    (hValue : Tendsto (fun i => A*(y i)^2+b/(y i)^3+D*(r i-w)^2)
      l (𝓝 (A*z^2+b/z^3+D*(max 0 (z-w))^2))) :
    Tendsto y l (𝓝 z) ∧ Tendsto r l (𝓝 (max w z)) := by
  let e (i : ι) :=
    A*(y i)^2+b/(y i)^3+D*(r i-w)^2 - (A*z^2+b/z^3+D*(max 0 (z-w))^2)
  have hE : Tendsto e l (𝓝 0) := by
    have hE' := hValue.sub_const (A*z^2+b/z^3+D*(max 0 (z-w))^2)
    rw [sub_self] at hE'
    exact hE'
  have hBoth : ∀ᶠ i in l,
      A*(y i-z)^2+D*(r i-max w (y i))^2 ≤ e i := by
    filter_upwards [hy,hr] with i hPositive hFeasible
    have hY := hMin (y i) hPositive
    have hR := mul_le_mul_of_nonneg_left (radial_projection_gap (w := w) hFeasible) hD.le
    unfold e
    linarith only [hY,hR]
  have hY : Tendsto y l (𝓝 z) := tendsto_from_quadratic_control hA hE <|
    hBoth.mono fun i hi => (le_add_of_nonneg_right (by positivity)).trans hi
  have hR : Tendsto (fun i => r i-max w (y i)) l (𝓝 0) :=
    tendsto_from_quadratic_control hD hE <| hBoth.mono fun i hi => by
      rw [sub_zero]
      exact (le_add_of_nonneg_left (by positivity)).trans hi
  refine ⟨hY, ?_⟩
  simpa only [zero_add, sub_add_cancel] using
    hR.add ((tendsto_const_nhds (x := w)).max hY)

set_option maxHeartbeats 800000 in
/-- The scaled depths of every finite-offset near-minimizer converge to the profile optimizer. -/
theorem finite_offset_near_minimizers_localize :
    let readCost (input : ℝ × ℝ × ℝ × (ℝ × ℝ)) :=
      normalizeCost 1 input.1 input.2.1 input.2.2.1 input.2.2.2
    ∀ {rho w : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap share : ℝ → ℝ},
    Tendsto (fun t : ℝ => (1-rho/cap t)/t) (𝓝[>] 0) (𝓝 w) →
    (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
    ∀ {p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}, (∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections) →
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (fun x => readCost (t^5*share t,t^5*(1-share t),cap t,x)) p.1 p.2
    let Q (t : ℝ) := sInf (H t '' cappedUnitDirections)
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let D := radialScaleCoefficient rho 1
    Tendsto (fun t => (H t (p t)-Q t)/t^2) (𝓝[>] 0) (𝓝 0) →
    ∃ z > 0,
      AllPathWeakGap.centeredProfile A b D w z =
        sInf (AllPathWeakGap.centeredProfile A b D w '' Ioi 0) ∧
      Tendsto (fun t => capGap (p t)/t) (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (fun t => (1-capMean (p t))/t) (𝓝[>] 0) (𝓝 (max w z)) := by
  intro readCost rho w hRoot cap share hw hs p hp H Q A b D hNear
  have hr : rho ∈ Ioo 0 1 := by
    obtain ⟨r, hBracket, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
    rw [hUnique rho hRoot]
    exact ⟨(by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
      hBracket.2.trans (by norm_num)⟩
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hOffset : Tendsto (fun t => 1-rho/cap t) (𝓝[>] 0) (𝓝 0) := by
    have h := hT.mul hw
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hPos] with t ht
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ ht.ne']
  have hRatio : Tendsto (fun t => rho/cap t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hOffset
  have hc : Tendsto cap (𝓝[>] 0) (𝓝 rho) := by
    have h := (tendsto_const_nhds (x := rho)).div hRatio one_ne_zero
    rw [div_one] at h
    exact h.congr (fun t => div_div_cancel₀ hr.1.ne')
  have hA : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hr.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  have hD : 0 < D := by
    have hn : 0 < 76-106*rho+72*rho^2 := by nlinarith only [sq_nonneg (rho-53/72)]
    have hd := sub_pos.mpr hr.2
    simpa [D,radialScaleCoefficient] using
      (div_pos (mul_pos hr.1 hn) (mul_pos (by norm_num) (pow_pos hd 2)))
  obtain ⟨zCurve,hOpt,-,-⟩ := ProfileHalfGap.centered_profile_optimizer hA hb hD
  let z := zCurve w
  let F := AllPathWeakGap.centeredProfile A b D w
  let v := F z
  let C0 := D*(max 0 (-w))^2
  let H0 (t : ℝ) := lineHessian (normalizeCost 1 0 0 (cap t)) (p t).1 (p t).2
  let E (t : ℝ) := (H t (p t)-capBaseline rho (cap t))/t^2
  have hz : 0 < z := (hOpt w).1.1
  have hMin : v = sInf (F '' Ioi 0) := (hOpt w).2.2.1
  have hGap (y : ℝ) (hy : 0 < y) : A*(y-z)^2 ≤ F y - F z :=
    (hOpt w).2.2.2.1 y hy
  have hScaledQ : Tendsto (fun t => (Q t-capBaseline rho (cap t))/t^2) (𝓝[>] 0) (𝓝 v) := by
    rw [hMin]
    simpa only [H, Q, F, A, b, D, capBaseline, AllPathWeakGap.centeredProfile,
      anchorScaleCoefficient, radialScaleCoefficient, mul_one, one_pow] using
      moving_cap_weak_gap_asymptotic hRoot hw hs
  have hScaled : Tendsto E (𝓝[>] 0) (𝓝 v) := by
    have h0 := hNear.add hScaledQ
    rw [zero_add] at h0
    apply h0.congr
    intro t
    simp only [E]
    ring
  have hUnscaled : Tendsto (fun t => H t (p t)-capBaseline rho (cap t)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := hScaled.mul (hT.pow 2)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hPos] with t ht
    exact div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')
  have hBase := cap_baseline_limit hr hc
  have hH : Tendsto (fun t => H t (p t)) (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) := by
    simpa only [zero_add, sub_add_cancel] using hUnscaled.add hBase
  have hBound : ∀ᶠ t in 𝓝[>] 0, capBaseline rho (cap t) ≤ H0 t ∧ H0 t ≤ H t (p t) := by
    filter_upwards [hPos,hc.eventually (Ioo_mem_nhds hr.1 hr.2),hp,hs] with t ht hct hpt hst
    have hct' : cap t ∈ Ioc 0 1 := ⟨hct.1,hct.2.le⟩
    refine ⟨(pure_anchor_glb_image hct hRoot).1 ⟨_,hpt,rfl⟩,?_⟩
    change H0 t ≤ lineHessian (normalizeCost 1 (t^5*share t) (t^5*(1-share t)) (cap t)) (p t).1 (p t).2
    rw [hessian_add_weights hct' hpt]
    have hI := fixedCap_inner_hessian_nonneg (β := 1) zero_le_one hct' hpt
    have hO := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hct' hpt
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (pow_nonneg ht.le _) hst.1) hI)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (pow_nonneg ht.le _)
        (sub_nonneg.mpr hst.2)) hO))
  have hH0 : Tendsto H0 (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) :=
    hBase.squeeze' hH (hBound.mono fun _ h => h.1) (hBound.mono fun _ h => h.2)
  have hLoc := moving_anchor_localization hr hRoot hc hp hH0
  obtain ⟨B,R,C,hB,hR,hC,hFeas,hCompare⟩ :=
    moving_cap_pointwise_lower hr hRoot hc hw hp hLoc hs
  have hModelGap (y : ℝ) (hy : 0 < y) : A*(y-z)^2 ≤
      (A*y^2+b/y^3+D*(max 0 (y-w))^2) - (A*z^2+b/z^3+D*(max 0 (z-w))^2) := by
    have h := hGap y hy
    dsimp [F, AllPathWeakGap.centeredProfile] at h
    linarith only [h]
  have hTarget : Tendsto (fun t => E t+C t) (𝓝[>] 0)
      (𝓝 (A*z^2+b/z^3+D*(max 0 (z-w))^2)) := by
    have h0 := hScaled.add hC
    change Tendsto (fun t => E t+C t) (𝓝[>] 0) (𝓝 (v+C0)) at h0
    have heq : v+C0 = A*z^2+b/z^3+D*(max 0 (z-w))^2 := by
      unfold v F C0 AllPathWeakGap.centeredProfile
      ring
    rw [heq] at h0
    exact h0
  have hCompare' (K : ℝ) (hK : K < A) : ∀ᶠ t in 𝓝[>] 0,
      K*(capGap (p t)/t)^2+B t/(capGap (p t)/t)^3+
      R t*((1-capMean (p t))/t-(1-rho/cap t)/t)^2 ≤ E t+C t := by
    filter_upwards [hCompare K hK] with t ht
    exact (sub_le_iff_le_add).1 ht
  have hY := hFeas.mono fun _ ht => ht.1
  have hYR := hFeas.mono fun _ ht => ht.2
  have hLower : ∀ᶠ t in 𝓝[>] 0,
      A*z^2+b/z^3+D*(max 0 (z-w))^2 ≤
        A*(capGap (p t)/t)^2+b/(capGap (p t)/t)^3+D*((1-capMean (p t))/t-w)^2 := by
    filter_upwards [hY,hYR] with t hy hr
    have hRad := mul_le_mul_of_nonneg_left (radial_projection_gap (w := w) hr) hD.le
    have hGap := hModelGap _ hy
    have hSq : 0 ≤ A*(capGap (p t)/t-z)^2 := by positivity
    have hSq' : 0 ≤ D*((1-capMean (p t))/t-max w (capGap (p t)/t))^2 := by positivity
    linarith only [hRad,hGap,hSq,hSq']
  have hValue := model_value_from_local_comparison hA hb hD hY hB hR hw hLower hTarget hCompare'
  exact ⟨z,hz,hMin,profile_localization hA hD hY hYR hModelGap hValue⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteOffsetLocalization
