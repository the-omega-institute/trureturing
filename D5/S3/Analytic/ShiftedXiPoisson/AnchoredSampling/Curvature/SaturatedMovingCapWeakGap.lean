/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SaturatedMovingCapWeakGap
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SaturatedMovingCapWeakGap
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Sharp moving-cap curvature when the offset eventually exceeds every lower bound below the optimal half-gap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

/-! The moving cap may approach the threshold along an unbounded normalized offset. -/

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedMovingCapWeakGap

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap
open private anchorScaleCoefficient anchorScaleCoefficient_pos leadingGap_pos from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
open private antiDirection antiDirection_unit antiDirection_sum anchor_trial_exact
  gapCoefficient gap_coefficient_at_zero radialCoefficient from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
open private pure_anchor_glb_image feasible_nonempty fixedCap_inner_hessian_nonneg
  fixedCap_outer_hessian_nonneg hessian_add_weights from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Localization
open private scaled_infimum_of_recovery_and_local_lower quadratic_profile_minimum from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Profile
open private halfGap from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Gap
open private moving_cap_regularized_gap_mixtures from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Gap
open private cap_radial_coefficient_limit moving_radial_identity moving_anchor_schur
  moving_anchor_localization from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Anchor
open private movingTrial capMean capGap capBaseline cap_baseline_limit chart_limit
  chart_of_two_depths sInf_sub_const from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

private theorem fifth_root_balance {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    let k := (3*b/(2*A)) ^ ((5 : ℝ)⁻¹)
    0 < k ∧ 3*b = 2*A*k^5 := by
  have hq : 0 < 3*b/(2*A) := by positivity
  intro k
  refine ⟨Real.rpow_pos_of_pos hq _, ?_⟩
  have hk : k^5 = 3*b/(2*A) := by
    dsimp only [k]
    rw [← Real.rpow_mul_natCast hq.le]
    norm_num
  rw [hk]
  field_simp [hA.ne']

private theorem offset_defect_limit {W : ℝ → ℝ} {k : ℝ}
    (hSlack : ∀ r < k, ∀ᶠ t in 𝓝[>] 0, r < W t) :
    Tendsto (fun t => max 0 (k-W t)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [hSlack (k-e) (sub_lt_self k he)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
  exact max_lt he (by linarith only [ht])

private theorem offset_cap_eventually_supercritical {rho k : ℝ} (hr : rho ∈ Ioo 0 1)
    (hk : 0 < k) {cap : ℝ → ℝ}
    (hc : Tendsto cap (𝓝[>] 0) (𝓝 rho))
    (hSlack : ∀ r < k, ∀ᶠ t in 𝓝[>] 0, r < (1 - rho / cap t) / t) :
    ∀ᶠ t in 𝓝[>] 0, rho < cap t := by
  filter_upwards [hc.eventually (Ioi_mem_nhds hr.1), hSlack 0 hk,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hct hwt ht
  have hcpos : 0 < cap t := hct
  have htpos : 0 < t := ht
  have hw := (div_pos_iff_of_pos_right htpos).mp hwt
  exact (div_lt_one hcpos).mp (by linarith only [hw])

private theorem saturated_trial_geometry {rho k : ℝ} (hr : rho ∈ Ioo 0 1) (hk : 0 < k)
    {cap : ℝ → ℝ} (hc : Tendsto cap (𝓝[>] 0) (𝓝 rho)) :
    let p (t : ℝ) := movingTrial k ((1 - rho / cap t) / t) t
    (∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections) ∧
      Tendsto (fun t => ((p t).1, (p t).2.1+(p t).2.2))
        (𝓝[>] 0) (𝓝 (((1 : ℝ),1),0)) := by
  intro p
  have hT0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hT : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hK := hT0.mul_const k
  rw [zero_mul] at hK
  have hOne := (tendsto_const_nhds (x := (1 : ℝ))).sub hK
  rw [sub_zero] at hOne
  have hInt : Tendsto (fun t => rho/cap t) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := rho)).div hc hr.1.ne'
    rw [div_self hr.1.ne'] at h
    exact h
  have hMean : Tendsto (fun t => min (1-t*k) (rho/cap t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hOne.min hInt
  have hEq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      1-t*max k ((1 - rho / cap t) / t) = min (1-t*k) (rho/cap t) := by
    filter_upwards [hT] with t ht
    rcases le_total k ((1 - rho / cap t) / t) with h | h
    · rw [max_eq_right h, mul_comm t, div_mul_cancel₀ _ ht.ne']
      have h' := (le_div_iff₀ ht).mp h
      rw [min_eq_right (by linarith only [h'])]
      ring
    · rw [max_eq_left h, min_eq_left]
      exact (show 1-t*k ≤ rho/cap t by linarith only [(div_le_iff₀ ht).mp h])
  have hMean' := hMean.congr' (hEq.mono fun _ ht => ht.symm)
  have hu : Tendsto (fun t => (p t).1.1) (𝓝[>] 0) (𝓝 1) := by
    simpa [p, movingTrial] using hMean'.sub hK
  have hv : Tendsto (fun t => (p t).1.2) (𝓝[>] 0) (𝓝 1) := by
    simpa [p, movingTrial] using hMean'.add hK
  constructor
  · filter_upwards [hu.eventually (Ioi_mem_nhds zero_lt_one), hT, hEq] with t hU ht hM
    refine ⟨⟨hU, ?_, ?_⟩, antiDirection_unit⟩
    · dsimp only [p, movingTrial]
      linarith only [mul_pos ht hk]
    · dsimp only [p, movingTrial]
      rw [hM]
      linarith only [min_le_left (1-t*k) (rho/cap t)]
  · simpa only [p, movingTrial, antiDirection_sum] using
      (hu.prodMk_nhds hv).prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))

private theorem radial_baseline_le {rho c m : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hc : c ∈ Ioo 0 1) (hm : m ∈ Ioc 0 1) :
    capBaseline rho c ≤ diagonalCurvature c m := by
  obtain ⟨r, _, _, hUnique, hMin, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have heq := hUnique rho hRoot
  subst rho
  obtain ⟨hBase, hStrict⟩ := hMin c hc
  by_cases hEq : m = min 1 (r/c)
  · simp [hEq, capBaseline]
  · have h1 := (fixed_cap_anchor_radial_threshold.1 c (min 1 (r/c)) hBase.1
      ((mul_le_of_le_one_right hc.1.le hBase.2).trans_lt hc.2)).1
    have h2 := (fixed_cap_anchor_radial_threshold.1 c m hm.1
      ((mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2)).1
    have hh := (hStrict m hm hEq).le
    rw [h1, h2] at hh
    exact hh

set_option maxHeartbeats 1200000 in
-- The lower comparison normalizes several rational curvature terms.
private theorem saturated_cap_lower {rho k a : ℝ} (hr : rho ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) {cap : ℝ → ℝ}
    (hc : Tendsto cap (𝓝[>] 0) (𝓝 rho))
    {p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : ∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections)
    (hLoc : Tendsto (fun t => ((p t).1, (p t).2.1+(p t).2.2))
      (𝓝[>] 0) (𝓝 (((1 : ℝ), 1),0)))
    {share : ℝ → ℝ} (hShare : ∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1)
    (hk : 0 < k) (hBalance : 3 * leadingGap rho 1 = 2 * anchorScaleCoefficient rho 1 * k^5)
    (ha : a < (5 / 3) * anchorScaleCoefficient rho 1 * k^2) :
    ∀ᶠ t in 𝓝[>] 0, a <
      (lineHessian (normalizeCost 1 (t^5*share t) (t^5*(1-share t)) (cap t)) (p t).1 (p t).2 -
        capBaseline rho (cap t))/t^2 := by
  let A := anchorScaleCoefficient rho 1
  let b := leadingGap rho 1
  let L := (5/3)*A*k^2
  let m (t : ℝ) := capMean (p t)
  let g (t : ℝ) := capGap (p t)
  let penalty (t : ℝ) :=
    share t*lineHessian (normalizeCost 0 1 0 (cap t)) (p t).1 (p t).2 +
    (1-share t)*lineHessian (normalizeCost 0 0 1 (cap t)) (p t).1 (p t).2
  let B (t : ℝ) := (g t)^3 * penalty t
  have hA : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hr.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  have hL : 0 < L := by unfold L; positivity
  have hlt : a/L < 1 := (div_lt_one hL).mpr ha
  obtain ⟨r, hr0, hr1⟩ := exists_between (max_lt zero_lt_one hlt)
  have hrpos : 0 < r := (le_max_left _ _).trans_lt hr0
  have hra : a < r*L := (div_lt_iff₀ hL).mp ((le_max_right _ _).trans_lt hr0)
  have hK : r*A < A := by nlinarith only [mul_pos (sub_pos.mpr hr1) hA]
  have hB : Tendsto B (𝓝[>] 0) (𝓝 b) :=
    moving_cap_regularized_gap_mixtures hr hc hp hLoc share hShare
  have hSchur := (chart_limit hc hLoc.fst_nhds).eventually (moving_anchor_schur hr hRoot
    (show r*A < (30*rho^2-33*rho+36)/(1-rho) by simpa [A,anchorScaleCoefficient] using hK))
  have hBnear := hB.eventually (Ioi_mem_nhds
    (show r*b < b by nlinarith only [mul_pos (sub_pos.mpr hr1) hb]))
  filter_upwards [hc.eventually (Ioo_mem_nhds hr.1 hr.2),hp,hSchur,hBnear,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hct hpt hSt hBt ht
  change 0 < t at ht
  have hu : 0 < (p t).1.1 := hpt.1.1
  have huv : (p t).1.1 < (p t).1.2 := hpt.1.2.1
  have hv : (p t).1.2 ≤ 1 := hpt.1.2.2
  have hg : 0 < g t := by dsimp [g,capGap,halfGap]; linarith only [huv]
  have hm : m t ∈ Ioc 0 1 := by
    constructor <;> dsimp [m,capMean] <;> linarith only [hu,huv,hv]
  have hR := radial_baseline_le hRoot hct hm
  have hAexact := hSt (p t).2 hpt.2
  rw [show (m t-g t,m t+g t) = (p t).1 from chart_of_two_depths _] at hAexact
  have hAnchor :
      r*A*(g t/t)^2 ≤
        (lineHessian (normalizeCost 1 0 0 (cap t)) (p t).1 (p t).2 -
          capBaseline rho (cap t))/t^2 := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ht _),
      div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')]
    linarith only [hR,hAexact]
  have hPexact : t^5*penalty t/t^2 = B t/(g t/t)^3 := by
    dsimp only [B]
    rw [div_pow]
    field_simp [ht.ne',hg.ne']
  have hpen := div_le_div_of_nonneg_right (le_of_lt hBt) (pow_nonneg (div_pos hg ht).le 3)
  have hOpt := (quadratic_profile_minimum hA hk hBalance (g t/t) (div_pos hg ht)).1
  have hOpt' := mul_le_mul_of_nonneg_left hOpt hrpos.le
  have hSplit := hessian_add_weights (α := 1) (β := t^5*share t) (γ := t^5*(1-share t))
    (show cap t ∈ Ioc 0 1 from ⟨hct.1,hct.2.le⟩) hpt
  rw [hSplit]
  have hRewrite :
      (lineHessian (normalizeCost 1 0 0 (cap t)) (p t).1 (p t).2 +
          t^5*share t * lineHessian (normalizeCost 0 1 0 (cap t)) (p t).1 (p t).2 +
          t^5*(1-share t) * lineHessian (normalizeCost 0 0 1 (cap t)) (p t).1 (p t).2 -
          capBaseline rho (cap t))/t^2 =
      (lineHessian (normalizeCost 1 0 0 (cap t)) (p t).1 (p t).2 -
        capBaseline rho (cap t))/t^2 + B t/(g t/t)^3 := by
    rw [← hPexact]
    dsimp only [penalty]
    ring
  rw [hRewrite]
  change r*b/(g t/t)^3 ≤ B t/(g t/t)^3 at hpen
  change r*L ≤ r*(A*(g t/t)^2+b/(g t/t)^3) at hOpt'
  rw [mul_add, ← mul_div_assoc] at hOpt'
  linarith only [hra,hOpt',hpen,hAnchor]

set_option maxHeartbeats 1200000 in
-- The recovery estimate rewrites the three weighted Hessian terms.
private theorem saturated_trial_limit {rho k : ℝ} (hr : rho ∈ Ioo 0 1) (hk : 0 < k)
    (hRoot : anchorRadialNumerator rho = 0) {cap : ℝ → ℝ}
    (hc : Tendsto cap (𝓝[>] 0) (𝓝 rho))
    (hSlack : ∀ r < k, ∀ᶠ t in 𝓝[>] 0, r < (1 - rho / cap t) / t)
    {share : ℝ → ℝ} (hShare : ∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) :
    let p (t : ℝ) := movingTrial k ((1 - rho / cap t) / t) t
    Tendsto (fun t =>
      (lineHessian (normalizeCost 1 (t^5*share t) (t^5*(1-share t)) (cap t)) (p t).1 (p t).2 -
        capBaseline rho (cap t))/t^2)
      (𝓝[>] 0) (𝓝 (anchorScaleCoefficient rho 1*k^2+leadingGap rho 1/k^3)) := by
  intro p
  let W (t : ℝ) := (1 - rho / cap t) / t
  let m (t : ℝ) := capMean (p t)
  let g (t : ℝ) := capGap (p t)
  let penalty (t : ℝ) :=
    share t*lineHessian (normalizeCost 0 1 0 (cap t)) (p t).1 (p t).2 +
    (1-share t)*lineHessian (normalizeCost 0 0 1 (cap t)) (p t).1 (p t).2
  let B (t : ℝ) := (g t)^3*penalty t
  obtain ⟨hp,hLoc⟩ := saturated_trial_geometry hr hk hc
  have hChart := chart_limit hc hLoc.fst_nhds
  have hD := (cap_radial_coefficient_limit hr hRoot).comp
    (hc.prodMk_nhds hChart.snd_nhds.fst_nhds)
  have hMax : Tendsto (fun t => max 0 (k-W t)) (𝓝[>] 0) (𝓝 0) :=
    offset_defect_limit hSlack
  have hRad := hD.mul (hMax.pow 2)
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hRad
  have hB : Tendsto B (𝓝[>] 0) (𝓝 (leadingGap rho 1)) :=
    moving_cap_regularized_gap_mixtures hr hc hp hLoc share hShare
  have hAcont : ContinuousAt (fun q : ℝ × ℝ × ℝ => gapCoefficient q.1 q.2.1 q.2.2)
      (rho,1,0) := by
    have hX : 1-rho ≠ 0 := (sub_pos.mpr hr.2).ne'
    unfold gapCoefficient
    fun_prop (disch := first | positivity | simp [hX])
  have hAv := gap_coefficient_at_zero (c := rho) zero_lt_one (by simpa using hr.2)
  have hA := hAcont.tendsto.comp hChart
  rw [show gapCoefficient rho 1 0 = anchorScaleCoefficient rho 1 by
    simpa [anchorScaleCoefficient] using hAv] at hA
  have hLimit := ((hA.mul_const (k^2)).add (hB.div_const (k^3))).add hRad
  rw [add_zero] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [hp,hc.eventually (Ioo_mem_nhds hr.1 hr.2),
    offset_cap_eventually_supercritical hr hk hc hSlack,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hpt hct hsuper ht
  change 0 < t at ht
  have hu : 0 < (p t).1.1 := hpt.1.1
  have huv : (p t).1.1 < (p t).1.2 := hpt.1.2.1
  have hv : (p t).1.2 ≤ 1 := hpt.1.2.2
  have hm : 0 < m t := by dsimp only [m,capMean]; linarith only [hu,huv]
  have hm1 : m t ≤ 1 := by dsimp only [m,capMean]; linarith only [huv,hv]
  have hg : 0 < g t := by dsimp only [g,capGap,halfGap]; linarith only [huv]
  have hmg : |g t| < m t := by
    rw [abs_of_pos hg]
    dsimp only [g,m,capGap,capMean,halfGap]
    linarith only [hu]
  have hx := (mul_le_of_le_one_right hct.1.le hm1).trans_lt hct.2
  have hGexact : g t = t*k := by dsimp [g,capGap,halfGap,p,movingTrial]; ring
  have hMexact : m t = 1-t*max k (W t) := by dsimp [m,capMean,p,movingTrial,W]; ring
  have hR : (1-m t)/t-W t = max 0 (k-W t) := by
    rw [hMexact,show 1-(1-t*max k (W t)) = t*max k (W t) by ring]
    rw [mul_comm t, mul_div_cancel_right₀ _ ht.ne']
    rcases le_total k (W t) with h | h
    · simp [max_eq_right h,max_eq_left (sub_nonpos.mpr h)]
    · simp [max_eq_left h,max_eq_right (sub_nonneg.mpr h)]
  have hW : 0 ≤ W t := div_nonneg (sub_nonneg.mpr ((div_lt_one hct.1).mpr hsuper).le) ht.le
  have hRexact := moving_radial_identity hct.1 hr hRoot ht hm hx
  change (diagonalCurvature (cap t) (m t)-capBaseline rho (cap t))/t^2 =
    radialCoefficient (cap t) rho (m t)*((1-m t)/t-W t)^2 -
      radialCoefficient (cap t) rho (min 1 (rho/cap t))*(max 0 (-W t))^2 at hRexact
  rw [hR, max_eq_left (neg_nonpos.mpr hW), zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, sub_zero] at hRexact
  have hAexact := anchor_trial_exact hm hx hmg
  rw [show (m t-g t,m t+g t) = (p t).1 from chart_of_two_depths _] at hAexact
  have hd : (p t).2 = antiDirection := rfl
  rw [← hd] at hAexact
  have hSplit := hessian_add_weights (α := 1) (β := t^5*share t) (γ := t^5*(1-share t))
    (show cap t ∈ Ioc 0 1 from ⟨hct.1,hct.2.le⟩) hpt
  have hPexact : t^5*penalty t/t^2 = B t/k^3 := by
    dsimp only [B]
    rw [hGexact]
    field_simp [ht.ne',hk.ne']
  have hATexact : (g t)^2*gapCoefficient (cap t) (m t) (g t)/t^2 =
      gapCoefficient (cap t) (m t) (g t)*k^2 := by
    nth_rw 1 [hGexact]
    field_simp [ht.ne']
  change gapCoefficient (cap t) (m t) (g t)*k^2+B t/k^3 +
      radialCoefficient (cap t) rho (m t)*(max 0 (k-W t))^2 = _
  rw [hSplit,hAexact,← hPexact,← hATexact,← hRexact]
  dsimp only [penalty]
  ring

set_option maxHeartbeats 1600000 in
-- The infimum argument connects localization, recovery and the scaled lower bound.
theorem saturated_moving_cap_weak_gap_asymptotic :
    let readCurvature := fun weights : ℝ × ℝ × ℝ =>
      sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        lineHessian (normalizeCost 1 weights.1 weights.2.1 weights.2.2) p.1 p.2)
        '' cappedUnitDirections)
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let b := leadingGap rho 1
    let k := (3*b/(2*A)) ^ ((5 : ℝ)⁻¹)
    (∀ r < k, ∀ᶠ t in 𝓝[>] 0, r < (1 - rho / cap t) / t) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
    let Q (t : ℝ) := readCurvature (t^5*share t,t^5*(1-share t),cap t)
    Tendsto (fun t => (Q t-diagonalCurvature (cap t) (rho/cap t))/t^2)
      (𝓝[>] 0) (𝓝 ((5/3)*A*k^2)) := by
  intro readCurvature rho hRoot cap hc
  have hAeq : anchorScaleCoefficient rho 1 = (30*rho^2-33*rho+36)/(1-rho) := by
    simp [anchorScaleCoefficient]
  simp (config := { zeta := false }) only [← hAeq]
  intro A b k hSlack share hShare Q
  have hr : rho ∈ Ioo 0 1 := by
    obtain ⟨r, hBracket, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
    rw [hUnique rho hRoot]
    exact ⟨(by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
      hBracket.2.trans (by norm_num)⟩
  have hA : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hr.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  obtain ⟨hk,hkBal⟩ := fifth_root_balance hA hb
  change 0 < k at hk
  change 3*b = 2*A*k^5 at hkBal
  let L := (5/3)*A*k^2
  have hKEq : A*k^2+b/k^3 = L :=
    ((quadratic_profile_minimum hA hk hkBal k hk).2.mpr rfl).symm
  have hSuper := offset_cap_eventually_supercritical hr hk hc hSlack
  have hT0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hT : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  let X := (ℝ × ℝ) × (ℝ × ℝ)
  let p (t : ℝ) := movingTrial k ((1 - rho / cap t) / t) t
  let H (t : ℝ) (x : X) := lineHessian (normalizeCost 1 0 0 (cap t)) x.1 x.2
  let G (t : ℝ) (x : X) :=
    lineHessian (normalizeCost 1 (t^5*share t) (t^5*(1-share t)) (cap t)) x.1 x.2
  let F (t : ℝ) (x : X) := G t x-capBaseline rho (cap t)
  have hCaps := hc.eventually (Ioo_mem_nhds hr.1 hr.2)
  have hBase := cap_baseline_limit hr hc
  have hBounds : ∀ᶠ t in 𝓝[>] 0, ∀ x ∈ cappedUnitDirections,
      capBaseline rho (cap t) ≤ H t x ∧ H t x ≤ G t x := by
    filter_upwards [hT,hCaps,hShare] with t ht hct hs x hx
    have hct' : cap t ∈ Ioc 0 1 := ⟨hct.1,hct.2.le⟩
    refine ⟨(pure_anchor_glb_image hct hRoot).1 ⟨x,hx,rfl⟩,?_⟩
    change H t x ≤ lineHessian (normalizeCost 1 (t^5*share t) (t^5*(1-share t)) (cap t)) x.1 x.2
    rw [hessian_add_weights hct' hx]
    have hI := fixedCap_inner_hessian_nonneg (β := 1) zero_le_one hct' hx
    have hO := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hct' hx
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (pow_nonneg ht.le _) hs.1) hI)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (pow_nonneg ht.le _)
        (sub_nonneg.mpr hs.2)) hO))
  have hBelow : ∀ᶠ t in 𝓝[>] 0, 0 ∈ lowerBounds (F t '' cappedUnitDirections) := by
    filter_upwards [hBounds] with t ht
    rintro _ ⟨x,hx,rfl⟩
    exact sub_nonneg.mpr ((ht x hx).1.trans (ht x hx).2)
  have hBdd : ∀ᶠ t in 𝓝[>] 0, BddBelow (F t '' cappedUnitDirections) :=
    hBelow.mono fun _ ht => ⟨0,ht⟩
  have hp : ∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections := (saturated_trial_geometry hr hk hc).1
  have hTrial : Tendsto (fun t => F t (p t)/t^2) (𝓝[>] 0) (𝓝 L) := by
    simpa only [← hKEq] using saturated_trial_limit hr hk hRoot hc hSlack hShare
  have hInf : Tendsto (fun t => sInf (F t '' cappedUnitDirections)) (𝓝[>] 0) (𝓝 0) := by
    have hSmall : Tendsto (fun t => F t (p t)) (𝓝[>] 0) (𝓝 0) := by
      refine (show Tendsto (fun t => (F t (p t)/t^2)*t^2)
          (𝓝[>] 0) (𝓝 0) from by simpa using hTrial.mul (hT0.pow 2)).congr' ?_
      filter_upwards [hT] with t ht
      exact div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')
    refine tendsto_const_nhds.squeeze' hSmall ?_ ?_
    · exact hBelow.mono fun t ht => le_csInf (feasible_nonempty.image (F t)) ht
    · filter_upwards [hp,hBdd] with t ht hb
      exact csInf_le hb ⟨_,ht,rfl⟩
  have hLimit : Tendsto (fun t => (sInf (F t '' cappedUnitDirections)-0)/t^2)
      (𝓝[>] 0) (𝓝 L) := by
    apply scaled_infimum_of_recovery_and_local_lower feasible_nonempty F 0 L 2 hBdd hInf
    · intro a ha
      filter_upwards [hp,hTrial.eventually (Iio_mem_nhds ha)] with t ht hv
      exact ⟨p t,ht,by simpa only [sub_zero] using hv⟩
    · intro path hPathMem hPath a ha
      have hG : Tendsto (fun t => G t (path t)) (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) := by
        have hCombined := hPath.add hBase
        rw [zero_add] at hCombined
        refine hCombined.congr fun t => ?_
        exact sub_add_cancel (G t (path t)) (capBaseline rho (cap t))
      have hH : Tendsto (fun t => H t (path t)) (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) := by
        refine hBase.squeeze' hG ?_ ?_
        · filter_upwards [hPathMem,hBounds] with t ht hB
          exact (hB (path t) ht).1
        · filter_upwards [hPathMem,hBounds] with t ht hB
          exact (hB (path t) ht).2
      have hLoc := moving_anchor_localization hr hRoot hc hPathMem hH
      simpa only [sub_zero] using saturated_cap_lower hr hRoot hc hPathMem hLoc hShare hk hkBal ha
  refine hLimit.congr' ?_
  filter_upwards [hBounds,hSuper,hCaps] with t ht hs hct
  have hBG : BddBelow (G t '' cappedUnitDirections) := by
    refine ⟨capBaseline rho (cap t),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (ht x hx).1.trans (ht x hx).2
  change (sInf (F t '' cappedUnitDirections)-0)/t^2 = (sInf (G t '' cappedUnitDirections)-
    diagonalCurvature (cap t) (rho/cap t))/t^2
  rw [sub_zero,sInf_sub_const feasible_nonempty hBG,capBaseline,
    min_eq_right ((div_lt_one hct.1).mpr hs).le]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedMovingCapWeakGap
