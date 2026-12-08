/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleSlope
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleSlope
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Topology.Order.Basic]
   utility: none
   digest: The sharp normalized anchored quadratic gap has an exact right-hand slope at zero. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingSlope
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingZeroGap


import Mathlib.Topology.Order.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleSlope

open AnchoredOptimalSampling (threeDesignCost)
open AnchoredSamplingUniqueness (legalRatios normalizedCost normalizedCost_strictConvex normalize_minimizer)
open AnchoredSamplingEndpointQuotient (quadraticGapQuotient scale_gap_quotient_unique)
open AnchoredSamplingSlope (displacement original_minimizer_sharp_slope)
open AnchoredSamplingZeroGap (cost_zero_sub_two_thirds gap_zero_sub_value optimizer_limits_at_zero)

private noncomputable abbrev a0 : ℝ := 2 / 3
private noncomputable abbrev b0 : ℝ := 1 / Real.sqrt 3
private noncomputable abbrev k0 : ℝ := 81 / 2 + 27 * Real.sqrt 3

private noncomputable def endpointFactor (r : ℝ) : ℝ :=
  9 * (3 * r + 1) / (2 * (r ^ 2 * (1 - r)))

private noncomputable def scaleDifference (t r : ℝ) : ℝ :=
  -1 / ((1 + Real.sqrt (1 - t * r)) * r * (1 - r)) - 1 / (4 * r)

private theorem cost_endpoint_factor {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    normalizedCost 0 r - normalizedCost 0 a0 = (r - a0) ^ 2 * endpointFactor r := by
  rw [cost_zero_sub_two_thirds hr]
  unfold endpointFactor a0
  ring

private theorem cost_scale_difference {t r : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    normalizedCost t r - normalizedCost 0 r = t * scaleDifference t r := by
  let s := Real.sqrt (1 - t * r)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s ^ 2 = 1 - t * r :=
    Real.sq_sqrt (sub_nonneg.mpr ((mul_le_of_le_one_left hr.1.le ht.2).trans hr.2.le))
  have hs1 : 1 + s ≠ 0 := by linarith
  have hr0 := hr.1.ne'
  have hr1 := (sub_pos.mpr hr.2).ne'
  unfold normalizedCost scaleDifference
  simp only [zero_mul, sub_zero, Real.sqrt_one, zero_div]
  change (1 + s) / (r ^ 2 * (1 - r)) - t / (4 * r) - (1 + 1) / (r ^ 2 * (1 - r)) =
    t * (-1 / ((1 + s) * r * (1 - r)) - 1 / (4 * r))
  field_simp
  linear_combination 4 * hs

private theorem endpoint_factor_sub {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hne : r ≠ a0) :
    endpointFactor r - k0 =
      (Real.sqrt 3 * r - 1)^2 * ((27 + 18 * Real.sqrt 3) * r + 9) /
        (2 * (r^2 * (1 - r))) := by
  have h := gap_zero_sub_value hr hne
  change quadraticGapQuotient (normalizedCost 0) a0 r - k0 = _ at h
  rw [quadraticGapQuotient, ite_eq_right hne, cost_endpoint_factor hr] at h
  rwa [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hne))] at h

private theorem endpoint_factor_lower {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hne : r ≠ a0) :
    k0 ≤ endpointFactor r := by
  rw [← sub_nonneg, endpoint_factor_sub hr hne]
  have hfac : 0 ≤ (27 + 18 * Real.sqrt 3) * r + 9 := by
    have := mul_nonneg (show 0 ≤ 27 + 18 * Real.sqrt 3 by positivity) hr.1.le
    linarith
  exact div_nonneg (mul_nonneg (sq_nonneg _) hfac)
    (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hr.2.le)))

private theorem endpoint_factor_continuous {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt endpointFactor r := by
  have h : 2 * (r ^ 2 * (1 - r)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hr.1.ne') (sub_pos.mpr hr.2).ne')
  unfold endpointFactor
  fun_prop

private theorem scale_difference_continuous {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ => scaleDifference p.1 p.2) (0, r) := by
  have hr1 : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have h₁ : (1 + Real.sqrt (1 - (0 : ℝ) * r)) * r * (1 - r) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hr.1.ne') hr1
  have h₂ : 4 * r ≠ 0 := mul_ne_zero (by norm_num) hr.1.ne'
  unfold scaleDifference
  fun_prop

private theorem anchor_slope {a : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t)) :
    Tendsto (fun t => (a t - a0) / t) (𝓝[Ioc 0 1] 0) (𝓝 (5 / 324)) := by
  let z (t : ℝ) : ℝ × ℝ := (a t, 1)
  have hz : ∀ t ∈ Ioc (0 : ℝ) 1, z t ∈ legalRatios ∧
      IsMinOn (fun p : ℝ × ℝ => threeDesignCost t p.1 p.2) legalRatios (z t) := by
    intro t ht
    obtain ⟨c, hc, hopt, _⟩ := scale_gap_quotient_unique ht
    have hc' : c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
    have hcm := normalize_minimizer ht hc' ((hopt (c, 1)).mpr rfl).2
    have he := (normalizedCost_strictConvex ht).eq_of_isMinOn (ha t ht).2 hcm (ha t ht).1 hc'
    exact (hopt (z t)).mpr (congrArg (fun v : ℝ => (v, (1 : ℝ))) he)
  exact (original_minimizer_sharp_slope z hz).2.2.1.mono_left
    (nhdsWithin_mono _ Ioc_subset_Ioi_self)

private theorem gap_scale_difference {t a r : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (ha : a ∈ Ioo 0 1)
    (hr : r ∈ Ioo 0 1) (hra : r ≠ a) :
    (quadraticGapQuotient (normalizedCost t) a r - endpointFactor r) / t =
      (scaleDifference t r - scaleDifference t a -
        (a - a0) / t * ((a - a0) * endpointFactor a) +
        endpointFactor r * ((a - a0) / t) * (2 * r - a - a0)) / (r - a) ^ 2 := by
  rw [quadraticGapQuotient, ite_eq_right hra]
  have h₁ := cost_scale_difference ht hr
  have h₂ := cost_scale_difference ht ha
  have h₃ := cost_endpoint_factor hr
  have h₄ := cost_endpoint_factor ha
  have h₅ : normalizedCost t r - normalizedCost t a =
      t * (scaleDifference t r - scaleDifference t a) +
        (r - a0) ^ 2 * endpointFactor r - (a - a0) ^ 2 * endpointFactor a := by linarith
  rw [h₅]
  field_simp [ht.1.ne', sub_ne_zero.mpr hra]
  ring

private theorem slope_constant :
    (scaleDifference 0 b0 - scaleDifference 0 a0 +
      k0 * (5 / 324) * (2 * b0 - a0 - a0)) / (b0 - a0)^2 = -39 / 8 - 17 / 4 * Real.sqrt 3 := by
  let s := Real.sqrt 3
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs₁ : 1 < s := by nlinarith
  have hs₂ : s < 2 := by nlinarith
  have hb : b0 = s / 3 := by
    change 1 / s = s / 3
    apply (div_eq_iff hs₀.ne').2
    nlinarith
  simp only [scaleDifference, a0, zero_mul, sub_zero, Real.sqrt_one, hb]
  change (-1 / ((1 + 1) * (s / 3) * (1 - s / 3)) - 1 / (4 * (s / 3)) -
    (-1 / ((1 + 1) * (2 / 3) * (1 - 2 / 3)) - 1 / (4 * (2 / 3))) +
    (81 / 2 + 27 * s) * (5 / 324) * (2 * (s / 3) - 2 / 3 - 2 / 3)) /
      (s / 3 - 2 / 3)^2 = -39 / 8 - 17 / 4 * s
  have hb₁ : 1 - s / 3 ≠ 0 := by linarith
  have hba : s / 3 - 2 / 3 ≠ 0 := by linarith
  have hthree : (3 : ℝ) - s ≠ 0 := by linarith
  have htwo : s - 2 ≠ 0 := by linarith
  field_simp [hs₀.ne', hb₁, hba, hthree, htwo]
  nlinarith [congrArg (fun y : ℝ => s * y) hs, congrArg (fun y : ℝ => s^2 * y) hs,
    congrArg (fun y : ℝ => s^3 * y) hs, congrArg (fun y : ℝ => s^4 * y) hs]

/-- Exact first-order rate of the sharp normalized anchored gap as the scale approaches zero. -/
theorem gap_coefficient_right_slope :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      Tendsto (fun t =>
        (quadraticGapQuotient (profile t) (a t) (b t) - (81 / 2 + 27 * Real.sqrt 3)) / t)
        (𝓝[Ioc 0 1] 0) (𝓝 (-39 / 8 - 17 / 4 * Real.sqrt 3)) := by
  dsimp only
  intro a b ha hb
  let l := 𝓝[Ioc (0 : ℝ) 1] 0
  obtain ⟨hA, hB, _⟩ := optimizer_limits_at_zero a b ha hb
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 0) := nhdsWithin_le_nhds
  have hd := anchor_slope ha
  have ha₀ : a0 ∈ Ioo (0 : ℝ) 1 := by norm_num [a0]
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hslt : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hba : b0 < a0 := (div_lt_iff₀ hs).2 (by
    change 1 < 2 / 3 * Real.sqrt 3
    linarith)
  have hb₀ : b0 ∈ Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr hs, hba.trans ha₀.2⟩
  have hK : endpointFactor b0 = k0 := by
    have h := endpoint_factor_sub hb₀ hba.ne
    have hcancel : Real.sqrt 3 * b0 = 1 := by simp [b0, hs.ne']
    rw [hcancel, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, zero_div] at h
    exact sub_eq_zero.mp h
  have hmem : ∀ᶠ t in l, t ∈ Ioc (0 : ℝ) 1 := self_mem_nhdsWithin
  have hone {r : ℝ → ℝ} (hR : Tendsto r l (𝓝 b0))
      (hRm : ∀ᶠ t in l, r t ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun t => (quadraticGapQuotient (normalizedCost t) (a t) (r t) - endpointFactor (r t)) / t)
        l (𝓝 (-39 / 8 - 17 / 4 * Real.sqrt 3)) := by
    have hQ := (endpoint_factor_continuous hb₀).tendsto.comp hR
    rw [hK] at hQ
    have hQr := (endpoint_factor_continuous ha₀).tendsto.comp hA
    have hFR := (scale_difference_continuous hb₀).tendsto.comp (ht.prodMk_nhds hR)
    have hFA := (scale_difference_continuous ha₀).tendsto.comp (ht.prodMk_nhds hA)
    have hc (v : ℝ) : Tendsto (fun _ : ℝ => v) l (𝓝 v) := tendsto_const_nhds
    have hdiff := hA.sub (hc a0)
    have hden := (hR.sub hA).pow 2
    have hnum := ((hFR.sub hFA).sub (hd.mul (hdiff.mul hQr))).add
      ((hQ.mul hd).mul ((((hc 2).mul hR).sub hA).sub (hc a0)))
    have hlim := hnum.div hden (pow_ne_zero 2 (sub_ne_zero.mpr hba.ne))
    simp only [sub_self, zero_mul, mul_zero, sub_zero, sub_sub] at hlim
    rw [← sub_sub, slope_constant] at hlim
    apply hlim.congr'
    filter_upwards [hmem, hRm, hR.eventually_lt hA hba] with t htm hr hlt
    simpa only [Pi.div_apply, Function.comp_apply, sub_sub] using
      (gap_scale_difference htm (ha t htm).1 hr hlt.ne).symm
  have hBmem : ∀ᶠ t in l, b t ∈ Ioo (0 : ℝ) 1 :=
    hmem.mono (fun _ ht' => (hb _ ht').1)
  apply (hone hB hBmem).squeeze' (hone tendsto_const_nhds (Eventually.of_forall (fun _ => hb₀)))
  · have ha_const : Tendsto (fun _ : ℝ => a0) l (𝓝 a0) := tendsto_const_nhds
    filter_upwards [hmem, hB.eventually_lt ha_const hba] with t htm hlt
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (endpoint_factor_lower (hb t htm).1 hlt.ne) _) htm.1.le
  · filter_upwards [hmem] with t htm
    rw [hK]
    exact div_le_div_of_nonneg_right (sub_le_sub_right ((hb t htm).2 hb₀) _) htm.1.le

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleSlope
