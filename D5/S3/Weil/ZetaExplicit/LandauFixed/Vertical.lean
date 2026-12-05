/- GID: D5/S3/Weil/ZetaExplicit/LandauFixed/Vertical
   generality: G
   mirror-B: D5/B/S3/Weil/ZetaExplicit/LandauFixed/Vertical
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-base normalized limits on the vertical edges of the Landau contour. -/

import D5.S3.Weil.ZetaExplicit.LandauRightVertical
import D5.S3.Weil.ZetaExplicit.LandauLeftVertical
import D5.S3.Weil.ZetaPntBase.ZetaConj
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Fixed-base normalized limits on the vertical edges of the Landau contour. -/

namespace D5.S3.Weil.ZetaExplicit.LandauFixed.Vertical

open Complex Finset MeasureTheory Filter
open scoped ArithmeticFunction
open scoped Real Topology ComplexConjugate

open D5.S3.Weil.ZetaExplicit.LandauRightVertical
open D5.S3.Weil.ZetaExplicit.LandauLeftVertical
open ConjectureMachines.Semantics.Riemann.DigammaBinet

private noncomputable def wave (g u : ℝ) : ℂ :=
  Complex.exp (((g : ℂ) * I) * u)

private noncomputable def average (g H : ℝ) : ℂ :=
  (∫ u in (1 : ℝ)..H, wave g u) / (H : ℂ)

private theorem norm_average_le_one (g : ℝ) {H : ℝ} (hH : 1 ≤ H) :
    ‖average g H‖ ≤ 1 := by
  have h0 : 0 < H := zero_lt_one.trans_le hH
  have hb := intervalLengthBound (g := g) hH
  rw [average, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  exact (div_le_one h0).mpr (hb.trans (by linarith))

private theorem average_tendsto (g : ℝ) :
    Tendsto (average g) atTop (𝓝 (if g = 0 then 1 else 0)) := by
  by_cases hg : g = 0
  · subst g
    simp only [ite_true]
    have h1 : Tendsto (fun H : ℝ => (1 : ℝ) - H⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0))
    have ht := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
    simpa only [Function.comp_def, Complex.ofReal_one] using ht.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      have hn : (H : ℂ) ≠ 0 := ofReal_ne_zero.mpr hH.ne'
      simp [average, wave]
      field_simp)
  · rw [ite_eq_right hg]
    have hlim : Tendsto (fun H : ℝ => (2 / |g|) * H⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0))
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    have hb := oscillatoryBound (V := H) hg
    rw [average, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hb hH.le

private theorem average_series_tendsto (a : ℕ → ℂ) (g : ℕ → ℝ) (ha : Summable fun n => ‖a n‖) :
    Tendsto (fun H : ℝ => ∑' n, a n * average (g n) H) atTop
      (𝓝 (∑' n, if g n = 0 then a n else 0)) := by
  apply tendsto_tsum_of_dominated_convergence ha
  · intro n
    by_cases hg : g n = 0
    · simpa [hg] using tendsto_const_nhds.mul (average_tendsto (g n))
    · simpa [hg] using tendsto_const_nhds.mul (average_tendsto (g n))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH n
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_average_le_one _ hH)


private theorem landau_average_terms {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    Tendsto (fun H : ℝ => (∫ t in 1..H, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
      (- deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / riemannZeta ((c : ℂ) + (t : ℂ) * I))) /
      (H : ℂ)) atTop
      (𝓝 (∑' n : ℕ, if Real.log x - Real.log (n : ℝ) = 0
        then (landauCoeff x c n : ℂ) else 0)) := by
  have hs : Summable (fun n => ‖(landauCoeff x c n : ℂ)‖) := by
    simpa [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (landauCoeff_nonneg hx.le _)] using coeff_summable x hc
  refine (average_series_tendsto (fun n => (landauCoeff x c n : ℂ))
    (fun n => Real.log x - Real.log (n : ℝ)) hs).congr (fun H => ?_)
  have h := (integralExpansion hx hc H).div_const (H : ℂ)
  rw [← h.tsum_eq]
  refine tsum_congr fun n => ?_
  simp [landauTerm, average, wave, intervalIntegral.integral_const_mul, mul_div_assoc]

/-- The von Mangoldt function extended by zero to noninteger real arguments. -/
noncomputable def realMangoldt (x : ℝ) : ℝ :=
  if x = (⌊x⌋₊ : ℝ) then Λ ⌊x⌋₊ else 0

private theorem diagonal_terms {x c : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, if Real.log x - Real.log (n : ℝ) = 0 then
      (landauCoeff x c n : ℂ) else 0) = (realMangoldt x : ℂ) := by
  have term_zero {n : ℕ} (hn : (n : ℝ) ≠ x) :
      (if Real.log x - Real.log (n : ℝ) = 0 then (landauCoeff x c n : ℂ) else 0) = 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [landauCoeff]
    · have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      apply ite_eq_right
      rw [sub_eq_zero]
      intro he
      exact hn (Real.log_injOn_pos hnp hx he.symm)
  by_cases h : x = (⌊x⌋₊ : ℝ)
  · rw [tsum_eq_single ⌊x⌋₊, realMangoldt, ite_eq_left h]
    · have hpos : 0 < (⌊x⌋₊ : ℝ) := h ▸ hx
      have hpow : (⌊x⌋₊ : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hpos c).ne'
      have hdiag : (landauCoeff x c ⌊x⌋₊ : ℂ) = (Λ ⌊x⌋₊ : ℂ) := by
        unfold landauCoeff
        have he := congrArg (fun y : ℝ => y ^ c) h
        change x ^ c = (⌊x⌋₊ : ℝ) ^ c at he
        rw [he]
        exact_mod_cast (mul_div_cancel₀ (Λ ⌊x⌋₊) hpow)
      rw [ite_eq_left (sub_eq_zero.mpr (congrArg Real.log h)), hdiag]
    · intro n hn
      exact term_zero (by rw [h]; exact_mod_cast hn)
  · rw [realMangoldt, ite_eq_right h, Complex.ofReal_zero]
    have heq : (fun n : ℕ => if Real.log x - Real.log (n : ℝ) = 0 then
        (landauCoeff x c n : ℂ) else 0) = fun _ => 0 := by
      funext n
      apply term_zero
      intro hx_n
      apply h
      rw [← hx_n, Nat.floor_natCast]
    rw [heq, tsum_zero]

/-- The normalized right edge retains precisely the zero-frequency Mangoldt coefficient. -/
theorem normalized_right_limit {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    Tendsto (fun H : ℝ => (∫ t in 1..H, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
      (- deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / riemannZeta ((c : ℂ) + (t : ℂ) * I))) /
      (H : ℂ)) atTop (𝓝 (realMangoldt x : ℂ)) := by
  rw [← diagonal_terms (c := c) hx]
  exact landau_average_terms hx hc

private noncomputable def z (t : ℝ) : ℂ := Real.pi * ((-1 / 4 : ℂ) + (t : ℂ) * I) / 2

private theorem exp_tendsto :
    Tendsto (fun t : ℝ => Complex.exp (z t * I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hscale : Tendsto (fun t : ℝ => (Real.pi / 2) * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale).congr (fun t => ?_)
  change Real.exp (-(Real.pi / 2 * t)) = ‖Complex.exp (z t * I)‖
  rw [Complex.norm_exp]
  apply congrArg Real.exp
  simp [z, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

private theorem tan_tendsto :
    Tendsto (fun t : ℝ => Complex.tan (z t)) atTop (𝓝 I) := by

  let e (t : ℝ) := Complex.exp (z t * I) ^ 2
  have he : Tendsto e atTop (𝓝 (0 : ℂ)) := by
    simpa [e] using exp_tendsto.pow 2
  have hone : Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim : Tendsto (fun t : ℝ => (1 - e t) * I / (e t + 1)) atTop (𝓝 I) := by
    have hh := ((hone.sub he).mul_const I).div
      (he.add hone) (by norm_num : (0 : ℂ) + 1 ≠ 0)
    simp only [sub_zero, one_mul, zero_add, div_one] at hh
    exact hh.congr (fun _ => rfl)
  refine hlim.congr fun t => ?_
  let b := Complex.exp (z t * I)
  have hb : b ≠ 0 := Complex.exp_ne_zero _
  have hexp : Complex.exp (-z t * I) = b⁻¹ := by
    rw [show -z t * I = -(z t * I) by ring, Complex.exp_neg]
  have hc : Complex.cos (z t) ≠ 0 := (cos_ne_zero_and_norm_tan_le_one_leftVertical t).1
  have hC : Complex.cos (z t) = (b + b⁻¹) / 2 := by
    rw [Complex.cos, hexp]
  have hB : b ^ 2 + 1 ≠ 0 := by
    intro h0
    have hz : b + b⁻¹ = 0 := by
      apply (mul_left_cancel₀ hb)
      rw [mul_add, mul_inv_cancel₀ hb, mul_zero, ← pow_two]
      exact h0
    exact hc (by rw [hC, hz, zero_div])
  change (1 - b ^ 2) * I / (b ^ 2 + 1) = Complex.tan (z t)
  rw [Complex.tan_eq_sin_div_cos]
  apply (div_eq_div_iff hB hc).2
  rw [Complex.sin, hexp, hC]
  change (1 - b ^ 2) * I * ((b + b⁻¹) / 2) = ((b⁻¹ - b) * I / 2) * (b ^ 2 + 1)
  field_simp [hb]

private theorem normalized_integral_tendsto_zero {f : ℝ → ℂ}
    (hf : Continuous f) (hlimit : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun H : ℝ => (∫ t in (1 : ℝ)..H, f t) / (H : ℂ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlimit (e / 2) (by positivity)
  let B := max M 1
  have hB : 1 ≤ B := le_max_right _ _
  let C := ‖∫ t in (1 : ℝ)..B, f t‖
  refine ⟨max B (2 * C / e + 1), fun H hH => ?_⟩
  have hbH : B ≤ H := (le_max_left _ _).trans hH
  have hC : 2 * C / e < H :=
    (lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_right _ _).trans hH)
  have hpos : 0 < H := zero_lt_one.trans_le (hB.trans hbH)
  have hsplit :
      (∫ t in (1 : ℝ)..H, f t) = (∫ t in (1 : ℝ)..B, f t) + (∫ t in B..H, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 1 B) (hf.intervalIntegrable B H)).symm
  have ht : ‖∫ t in B..H, f t‖ ≤ (e / 2) * (H - B) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hbH)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hbH] at ht
    exact (by simpa using hM t ((le_max_left _ _).trans ht.1.le) :
      ‖f t‖ < e / 2).le
  rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    div_lt_iff₀ hpos, hsplit]
  have hhalf : C < e * H / 2 := by
    have hscaled := (div_lt_iff₀ he).mp hC
    nlinarith
  have ht' : ‖∫ t in B..H, f t‖ ≤ e * H / 2 := by
    apply ht.trans
    have h := mul_le_mul_of_nonneg_left (sub_le_self H (zero_le_one.trans hB))
      (by positivity : 0 ≤ e / 2)
    linarith
  exact (norm_add_le _ _).trans_lt (by dsimp [C] at hhalf; linarith)

private noncomputable def left (t : ℝ) : ℂ := (-1 / 4 : ℂ) + (t : ℂ) * I
private noncomputable def shifted (t : ℝ) : ℂ := (3 / 4 : ℂ) + (t : ℂ) * I
private noncomputable def constPart : ℂ := Complex.log (2 * (Real.pi : ℂ)) + (Real.pi : ℂ) / 2 * I

private noncomputable def leftError (t : ℝ) : ℂ :=
  logDeriv riemannZeta (left t) + Complex.log (shifted t) +
    logDeriv riemannZeta (1 - left t) - constPart

private theorem leftError_eq (t : ℝ) :
    leftError t = -(Complex.digamma (shifted t) - Complex.log (shifted t)) +
      (left t)⁻¹ + (Real.pi : ℂ) / 2 * (Complex.tan (z t) - I) := by
  have hs : left t + 1 = shifted t := by unfold left shifted; ring
  have hn (n : ℕ) : left t ≠ -(n : ℂ) := by simpa [left] using leftVertical_ne_intCast t (-n)
  have hd := Complex.digamma_apply_add_one (left t) hn
  rw [hs] at hd
  have hfe := logDeriv_riemannZeta_one_sub (leftVertical_ne_intCast t)
    (riemannZeta_leftVertical_ne_zero t)
  change logDeriv riemannZeta (left t) =
    -logDeriv riemannZeta (1 - left t) + Complex.log (2 * (Real.pi : ℂ)) -
      Complex.digamma (left t) + (Real.pi : ℂ) / 2 * Complex.tan (z t) at hfe
  unfold leftError constPart
  rw [hfe]
  change _ = -(Complex.digamma (shifted t) - Complex.log (shifted t)) +
      (left t)⁻¹ + (Real.pi : ℂ) / 2 * (Complex.tan (z t) - I)
  linear_combination hd

private theorem shifted_digamma_tendsto :
    Tendsto (fun t => Complex.digamma (shifted t) - Complex.log (shifted t)) atTop (𝓝 0) := by
  have hb : Tendsto (fun t : ℝ => ((2 + Real.pi) / 4) * t⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  apply squeeze_zero_norm' _ hb
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hn : t ≤ ‖shifted t‖ := by
    simpa [shifted] using im_le_norm (shifted t)
  have hr : 0 < (shifted t).re := by norm_num [shifted]
  refine (norm_digamma_sub_log_le_two_add_pi_div_four_norm hr).trans ?_
  rw [← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hn (by norm_num))

private theorem left_inv_tendsto :
    Tendsto (fun t => (left t)⁻¹) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero :
    Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hn : t ≤ ‖left t‖ := by simpa [left] using im_le_norm (left t)
  rw [norm_inv]
  exact inv_anti₀ ht hn

private theorem leftError_tendsto : Tendsto leftError atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => (Real.pi : ℂ) / 2 * (Complex.tan (z t) - I)) atTop (𝓝 0) := by
    have hI : Tendsto (fun _ : ℝ => I) atTop (𝓝 I) := tendsto_const_nhds
    simpa using (tan_tendsto.sub hI).const_mul ((Real.pi : ℂ) / 2)
  have h := (shifted_digamma_tendsto.neg.add left_inv_tendsto).add ht
  simp only [neg_zero, add_zero] at h
  exact h.congr (fun t => (leftError_eq t).symm)

private theorem power_reflect {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ s = (x : ℂ) * ((x⁻¹ : ℝ) : ℂ) ^ (1 - s) := by
  have h := ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero h,
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_pos.mpr hx).ne'),
    ← ofReal_log hx.le, ← ofReal_log (inv_pos.mpr hx).le, Real.log_inv, ofReal_neg]
  conv_rhs =>
    lhs
    rw [← Complex.exp_log h, ← ofReal_log hx.le]
  rw [← Complex.exp_add]
  congr 1
  ring

private noncomputable def s (t : ℝ) : ℂ := (-1 / 4 : ℂ) + (t : ℂ) * I
private noncomputable def w (t : ℝ) : ℂ := (5 / 4 : ℂ) + (t : ℂ) * I

private theorem conjugate_eq (t : ℝ) : 1 - s t = conj (w t) := by
  simp [s, w, map_add, map_mul, map_div₀, map_ofNat]
  ring

private theorem reflected_point {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (x : ℂ) ^ s t * (-logDeriv riemannZeta (1 - s t)) =
      (x : ℂ) * conj (((x⁻¹ : ℝ) : ℂ) ^ w t * (-logDeriv riemannZeta (w t))) := by
  have harg : (((x⁻¹ : ℝ) : ℂ)).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg (inv_pos.mpr hx).le]
    exact Real.pi_ne_zero.symm
  rw [power_reflect hx, conjugate_eq, cpow_conj _ _ harg, conj_ofReal, logDerivZeta_conj',
    map_mul, map_neg]
  ring

private theorem reflected_integral {x : ℝ} (hx : 0 < x) (H : ℝ) :
    (∫ t in (1 : ℝ)..H, (x : ℂ) ^ s t * (-logDeriv riemannZeta (1 - s t))) / (H : ℂ) =
      (x : ℂ) * conj ((∫ t in (1 : ℝ)..H, ((x⁻¹ : ℝ) : ℂ) ^ w t *
        (-logDeriv riemannZeta (w t))) / (H : ℂ)) := by
  simp_rw [reflected_point hx]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_conj, map_div₀, conj_ofReal,
    mul_div_assoc]

private theorem norm_wave (g u : ℝ) : ‖wave g u‖ = 1 := by
  simp [wave, Complex.norm_exp]

private theorem phase_mul_leftError_tendsto (g : ℝ) :
    Tendsto (fun t : ℝ => leftError t * wave g t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_mul, norm_wave, mul_one, norm_zero] using leftError_tendsto.norm

private theorem continuous_zeta_logDeriv_comp {f : ℝ → ℂ} (hf : Continuous f)
    (h1 : ∀ t, f t ≠ 1) (hn : ∀ t, riemannZeta (f t) ≠ 0) :
    Continuous (fun t => logDeriv riemannZeta (f t)) := by
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  have ha : AnalyticAt ℂ riemannZeta (f t) := analyticOn_riemannZeta (f t) (h1 t)
  rw [show (fun t => logDeriv riemannZeta (f t)) =
      (fun z => deriv riemannZeta z / riemannZeta z) ∘ f by ext; rw [logDeriv_apply]; rfl]
  exact (ha.deriv.continuousAt.div ha.continuousAt (hn t)).comp hf.continuousAt

private theorem continuous_leftError : Continuous leftError := by
  have hleft : Continuous left := by unfold left; fun_prop
  have hshift : Continuous shifted := by unfold shifted; fun_prop
  have hshift_re (t : ℝ) : 0 < (shifted t).re := by norm_num [shifted]
  have hlog : Continuous (fun t => Complex.log (shifted t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (.inl (hshift_re t)))).continuousAt.comp
        hshift.continuousAt
  have hl := continuous_zeta_logDeriv_comp hleft
    (fun t => by simpa [left] using leftVertical_ne_intCast t 1)
    riemannZeta_leftVertical_ne_zero
  have hre (t : ℝ) : 1 < (1 - left t).re := by norm_num [left]
  have hr := continuous_zeta_logDeriv_comp (continuous_const.sub hleft)
    (fun t he => by
      change 1 - left t = 1 at he
      simpa [he] using hre t)
    (fun t => riemannZeta_ne_zero_of_one_lt_re (hre t))
  exact ((hl.add hlog).add hr).sub continuous_const

private theorem avg_log_tendsto {g : ℝ} (hg : 0 < g) :
    Tendsto (fun H : ℝ => (∫ t in 1..H, Complex.log (shifted t) * wave g t) / (H : ℂ))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun H : ℝ => Real.log H / H) atTop (𝓝 0) := by
    simpa only [id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hscale : Tendsto (fun H : ℝ => (20 / g) * (H⁻¹ + Real.log H / H)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hinv.add hlog).const_mul (20 / g)
  apply squeeze_zero_norm' _ hscale
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH
  have hpos : 0 < H := zero_lt_one.trans_le hH
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  calc
    _ ≤ (20 * (1 + Real.log H) / g) / H :=
      div_le_div_of_nonneg_right (norm_integral_log_mul_exp_le hg hH) hpos.le
    _ = _ := by ring

private theorem normalized_left_tendsto {x : ℝ} (hx : 1 < x)
    (hright : Tendsto (fun H : ℝ =>
      (∫ t in 1..H, ((x⁻¹ : ℝ) : ℂ) ^ w t * (-logDeriv riemannZeta (w t))) /
        (H : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun H : ℝ =>
      (∫ t in 1..H, (x : ℂ) ^ s t * (-logDeriv riemannZeta (s t))) /
        (H : ℂ)) atTop (𝓝 0) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hg : 0 < Real.log x := Real.log_pos hx
  let a : ℂ := ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ)
  let mode := wave (Real.log x)
  let fLog (t : ℝ) := Complex.log (shifted t) * mode t
  let fError (t : ℝ) := leftError t * mode t
  let fConst (t : ℝ) := constPart * mode t
  let fReflection (t : ℝ) := (x : ℂ) ^ s t * (-logDeriv riemannZeta (1 - s t))
  have hm : Continuous mode := by
    change Continuous (fun t : ℝ => Complex.exp (((Real.log x : ℂ) * I) * t))
    fun_prop
  have hshift : Continuous shifted := by unfold shifted; fun_prop
  have hshift_re (t : ℝ) : 0 < (shifted t).re := by norm_num [shifted]
  have hlog : Continuous (fun t => Complex.log (shifted t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (.inl (hshift_re t)))).continuousAt.comp
        hshift.continuousAt
  have hLg : Continuous fLog := hlog.mul hm
  have hErr : Continuous fError := continuous_leftError.mul hm
  have hC : Continuous fConst := continuous_const.mul hm
  have hpow (t : ℝ) : (x : ℂ) ^ s t = a * mode t := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx0.ne'), ← ofReal_log hx0.le]
    have he : (Real.log x : ℂ) * s t =
        ((Real.log x * (-1 / 4) : ℝ) : ℂ) + ((Real.log x : ℂ) * I) * t := by
      push_cast
      dsimp [s]
      ring
    rw [he, exp_add, ← ofReal_exp, ← Real.rpow_def_of_pos hx0]
    rfl
  have hRef : Continuous fReflection := by
    have hs : Continuous s := by unfold s; fun_prop
    have hre (t : ℝ) : 1 < (1 - s t).re := by norm_num [s]
    have hz := continuous_zeta_logDeriv_comp (continuous_const.sub hs)
      (fun t he => by change 1 - s t = 1 at he; simpa [he] using hre t)
      (fun t => riemannZeta_ne_zero_of_one_lt_re (hre t))
    have hP : Continuous (fun t => a * mode t) := continuous_const.mul hm
    have hZ : Continuous (fun t => logDeriv riemannZeta (1 - s t)) := hz
    simp only [fReflection, hpow]
    exact hP.mul hZ.neg
  have id (t : ℝ) :
      (x : ℂ) ^ s t * (-logDeriv riemannZeta (s t)) =
        a * fLog t - a * fError t - a * fConst t - fReflection t := by
    simp only [fLog, fError, fConst, fReflection, hpow, leftError]
    change _ = a * (Complex.log (shifted t) * mode t) -
      a * ((logDeriv riemannZeta (s t) + Complex.log (shifted t) +
        logDeriv riemannZeta (1 - s t) - constPart) * mode t) -
      a * (constPart * mode t) - a * mode t * (-logDeriv riemannZeta (1 - s t))
    ring
  have hLg0 : Tendsto (fun H : ℝ => (∫ t in 1..H, fLog t) / (H : ℂ)) atTop (𝓝 0) :=
    avg_log_tendsto hg
  have hErr0 : Tendsto (fun H : ℝ => (∫ t in 1..H, fError t) / (H : ℂ)) atTop (𝓝 0) :=
    normalized_integral_tendsto_zero hErr (phase_mul_leftError_tendsto (Real.log x))
  have hc0 : Tendsto (fun H : ℝ => (∫ t in 1..H, fConst t) / (H : ℂ)) atTop (𝓝 0) := by
    have hw := average_tendsto (Real.log x)
    rw [ite_eq_right hg.ne'] at hw
    have hm' := hw.const_mul constPart
    simpa only [mul_zero, fConst, mode, intervalIntegral.integral_const_mul,
      mul_div_assoc, average] using hm'
  have href0 : Tendsto (fun H : ℝ => (∫ t in 1..H, fReflection t) / (H : ℂ)) atTop (𝓝 0) := by
    have hc := (Complex.continuous_conj.tendsto (0 : ℂ)).comp hright
    have hh := hc.const_mul (x : ℂ)
    simpa only [map_zero, mul_zero, Function.comp_def, fReflection, reflected_integral hx0] using hh
  have hAll := (((hLg0.const_mul a).sub (hErr0.const_mul a)).sub (hc0.const_mul a)).sub href0
  simp only [mul_zero, sub_zero] at hAll
  refine hAll.congr (fun H => ?_)
  have aLog : Continuous (fun t => a * fLog t) := continuous_const.mul hLg
  have aErr : Continuous (fun t => a * fError t) := continuous_const.mul hErr
  have aConst : Continuous (fun t => a * fConst t) := continuous_const.mul hC
  simp_rw [id]
  have h1 := intervalIntegral.integral_sub (((aLog.sub aErr).sub aConst).intervalIntegrable
      (μ := volume) 1 H) (hRef.intervalIntegrable 1 H)
  have h2 := intervalIntegral.integral_sub ((aLog.sub aErr).intervalIntegrable
      (μ := volume) 1 H) (aConst.intervalIntegrable 1 H)
  have h3 := intervalIntegral.integral_sub (aLog.intervalIntegrable (μ := volume) 1 H)
    (aErr.intervalIntegrable 1 H)
  simp only [Pi.sub_apply] at h1 h2 h3
  rw [h1, h2, h3]
  simp only [intervalIntegral.integral_const_mul, sub_div, mul_div_assoc]

/-- At every positive log-frequency, the normalized left-edge integral tends to zero. -/
theorem normalized_left_limit {x : ℝ} (hx : 1 < x) :
    Tendsto (fun H : ℝ => (∫ t in 1..H, (x : ℂ) ^ ((-1 / 4 : ℂ) + (t : ℂ) * I) *
      (-logDeriv riemannZeta ((-1 / 4 : ℂ) + (t : ℂ) * I))) / (H : ℂ)) atTop (𝓝 0) := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hInv_lt : x⁻¹ < 1 := (inv_lt_one₀ hx₀).2 hx
  have hInv_pos : 0 < x⁻¹ := inv_pos.mpr hx₀
  have hzero : realMangoldt x⁻¹ = 0 := by
    unfold realMangoldt
    rw [Nat.floor_eq_zero.mpr hInv_lt, Nat.cast_zero, ite_eq_right hInv_pos.ne']
  apply normalized_left_tendsto hx
  have hh := normalized_right_limit (c := 5 / 4) hInv_pos (by norm_num)
  simpa only [hzero, Complex.ofReal_zero, w, Complex.ofReal_div, Complex.ofReal_ofNat,
    logDeriv_apply, neg_div] using hh

end D5.S3.Weil.ZetaExplicit.LandauFixed.Vertical
