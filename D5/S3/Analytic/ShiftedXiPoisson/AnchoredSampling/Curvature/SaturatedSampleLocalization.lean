/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SaturatedSampleLocalization
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SaturatedSampleLocalization
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The optimal scaled half-gap and radial centering in the saturated moving-cap regime. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ModelComparison

/-! Depth localization of directional Hessian samples in the saturated regime. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedSampleLocalization

open Set Filter Topology
open FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap MovingCapWeakGap
open SaturatedMovingCapWeakGap ProfileHalfGap AllPathWeakGap

set_option maxHeartbeats 800000 in
/-- Saturated near-minimizers have limiting half-gap and track the free radial depth. -/
theorem saturated_near_minimizers_localize :
    let readHessian (input : ℝ × ℝ × ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      lineHessian (normalizeCost 1 input.1 input.2.1 input.2.2.1) input.2.2.2.1 input.2.2.2.2
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap share : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let k := (3*b/(2*A))^((5 : ℝ)⁻¹)
    (∀ a < k, ∀ᶠ t in 𝓝[>] 0, a < (1-rho/cap t)/t) →
    (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
    ∀ {p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}, (∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections) →
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readHessian (t^5*share t,t^5*(1-share t),cap t,p)
    let Q (t : ℝ) := sInf (H t '' cappedUnitDirections)
    Tendsto (fun t => (H t (p t)-Q t)/t^2) (𝓝[>] 0) (𝓝 0) →
    Tendsto (fun t => capGap (p t)/t) (𝓝[>] 0) (𝓝 k) ∧
    Tendsto (fun t => (rho/cap t-capMean (p t))/t) (𝓝[>] 0) (𝓝 0) := by
  intro readHessian rho hRoot cap share hc A b k hSlack hs p hp H Q hNear
  have hr : rho ∈ Ioo 0 1 := by
    obtain ⟨r, hBracket, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
    rw [hUnique rho hRoot]
    exact ⟨(by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
      hBracket.2.trans (by norm_num)⟩
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hA : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hr.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  let D := radialScaleCoefficient rho 1
  have hD : 0 < D := by
    have hn : 0 < 76-106*rho+72*rho^2 := by nlinarith only [sq_nonneg (rho-53/72)]
    have hd := sub_pos.mpr hr.2
    simpa [D,radialScaleCoefficient] using
      (div_pos (mul_pos hr.1 hn) (mul_pos (by norm_num) (pow_pos hd 2)))
  obtain ⟨hk,hBal⟩ := fifth_root_balance hA hb
  change 0 < k at hk
  change 3*b = 2*A*k^5 at hBal
  have hOffsetPositive := hSlack 0 hk
  let v := A*k^2+b/k^3
  let H0 (t : ℝ) := lineHessian (normalizeCost 1 0 0 (cap t)) (p t).1 (p t).2
  let E (t : ℝ) := (H t (p t)-capBaseline rho (cap t))/t^2
  have hEq : v = (5/3)*A*k^2 := by
    unfold v
    field_simp [hk.ne']
    linear_combination hBal
  have hScaledQ : Tendsto (fun t => (Q t-capBaseline rho (cap t))/t^2) (𝓝[>] 0) (𝓝 v) := by
    rw [hEq]
    have h := saturated_moving_cap_weak_gap_asymptotic hRoot hc
      (by simpa only [k,A,b,anchorScaleCoefficient,mul_one,one_pow,div_one] using hSlack) hs
    have h' : Tendsto (fun t => (Q t-diagonalCurvature (cap t) (rho/cap t))/t^2)
        (𝓝[>] 0) (𝓝 ((5/3)*A*k^2)) := by
      simpa only [Q,H,readHessian,A,k,b,anchorScaleCoefficient,mul_one,one_pow,div_one] using h
    refine h'.congr' ?_
    filter_upwards [hOffsetPositive,hPos] with t hw ht
    have hNumerator : 0 < 1-rho/cap t := (div_pos_iff_of_pos_right ht).mp hw
    have hLe : rho/cap t ≤ 1 := by linarith only [hNumerator]
    simp [capBaseline, min_eq_right hLe]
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
  have hClipped : Tendsto (fun t : ℝ => max 0 (-((1-rho/cap t)/t))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hOffsetPositive] with t ht
    exact (max_eq_left (neg_nonpos.mpr ht.le)).symm
  obtain ⟨B,R,C,hB,hR,hC,hFeas,hCompare⟩ :=
    pointwise_lower_of_clipped_offset_limit hr hRoot hc hClipped hp hLoc hs
  have hMin (y : ℝ) (hy : 0 < y) : A*(y-k)^2 ≤ A*y^2+b/y^3-v := by
    obtain ⟨z,hOpt,_,_⟩ := centered_profile_optimizer hA hb hD
    let w := max k y
    have hkW : k ≤ w := le_max_left _ _
    have hyW : y ≤ w := le_max_right _ _
    have hz : z w = k := (hOpt w).2.2.2.2.2.1 hkW
    have h := (hOpt w).2.2.2.1 y hy
    change A*(y-z w)^2 ≤ centeredProfile A b D w y-centeredProfile A b D w (z w) at h
    have hw : 0 ≤ w := hk.le.trans hkW
    rw [hz] at h
    simpa only [centeredProfile, max_eq_left (sub_nonpos.mpr hyW),
      max_eq_left (sub_nonpos.mpr hkW), max_eq_left (neg_nonpos.mpr hw),
      zero_pow (by decide : (2 : ℕ) ≠ 0), sub_self, mul_zero, add_zero, v] using h
  let x (t : ℝ) := (rho/cap t-capMean (p t))/t
  have hCompare' (K : ℝ) (hK : K < A) : ∀ᶠ t in 𝓝[>] 0,
      K*(capGap (p t)/t)^2+B t/(capGap (p t)/t)^3+R t*(x t)^2 ≤ E t+C t := by
    filter_upwards [hCompare K hK] with t ht
    have hx : (1-capMean (p t))/t-(1-rho/cap t)/t = x t := by
      rw [← sub_div]
      congr 1
      ring
    rw [← hx]
    exact (sub_le_iff_le_add).1 ht
  have hTarget : Tendsto (fun t => E t+C t) (𝓝[>] 0) (𝓝 v) := by
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hScaled.add hC
  have hY := hFeas.mono fun _ h => h.1
  have hModelLower : ∀ᶠ t in 𝓝[>] 0, v ≤
      A*(capGap (p t)/t)^2+b/(capGap (p t)/t)^3+D*(x t-0)^2 := by
    filter_upwards [hY] with t ht
    have hSq : 0 ≤ A*(capGap (p t)/t-k)^2 := by positivity
    have hRad : 0 ≤ D*(x t-0)^2 := by positivity
    linarith only [hSq,hRad,hMin _ ht]
  have hValue := model_value_from_local_comparison hA hb hD hY hB hR
    (tendsto_const_nhds (x := (0 : ℝ))) hModelLower hTarget
    (fun K hK => by simpa only [sub_zero] using hCompare' K hK)
  let excess (t : ℝ) := A*(capGap (p t)/t)^2+b/(capGap (p t)/t)^3+D*(x t)^2-v
  have hExcess : Tendsto excess (𝓝[>] 0) (𝓝 0) := by
    simpa only [excess, sub_zero, sub_self] using hValue.sub_const v
  have hBoth : ∀ᶠ t in 𝓝[>] 0,
      A*(capGap (p t)/t-k)^2+D*(x t)^2 ≤ excess t := by
    filter_upwards [hY] with t ht
    unfold excess
    linarith only [hMin _ ht]
  refine ⟨tendsto_from_quadratic_control hA hExcess ?_, tendsto_from_quadratic_control hD hExcess ?_⟩
  · exact hBoth.mono fun _ ht => (le_add_of_nonneg_right (by positivity)).trans ht
  · exact hBoth.mono fun _ ht => by
      rw [sub_zero]
      exact (le_add_of_nonneg_left (by positivity)).trans ht

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedSampleLocalization
