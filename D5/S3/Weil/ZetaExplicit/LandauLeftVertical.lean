/- GID: D5/S3/Weil/ZetaExplicit/LandauLeftVertical
   generality: G
   mirror-B: D5/B/S3/Weil/ZetaExplicit/LandauLeftVertical
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A uniform bound and a zero normalized limit for the left edge of the Landau contour. -/

import D5.S3.Weil.Mertens.Cryptids.DigammaBinet
import D5.S3.Weil.ZetaExplicit.LandauRightVertical
import D5.S3.Weil.ZetaPntBase.ZetaConj
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace D5.S3.Weil.ZetaExplicit.LandauLeftVertical

open Complex MeasureTheory
open scoped Real
open ConjectureMachines.Semantics.Riemann.DigammaBinet

/-- Integration by parts keeps the logarithmic growth in the endpoint and derivative terms. -/
private theorem norm_integral_log_mul_exp_le {g V : ℝ} (hg : 0 < g) (hV : 1 ≤ V) :
    ‖∫ t in 1..V, Complex.log ((3 / 4 : ℂ) + t * I) *
      Complex.exp (((g : ℂ) * I) * t)‖ ≤ 20 * (1 + Real.log V) / g := by
  let z (t : ℝ) := (3 / 4 : ℂ) + t * I
  let f (t : ℝ) := Complex.log (z t)
  let d (t : ℝ) := (z t)⁻¹ * I
  let k := (g : ℂ) * I
  let wave (t : ℝ) := Complex.exp (k * t)
  let prim (t : ℝ) := wave t / k
  have hk : k ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hg.ne') I_ne_zero
  have hkNorm : ‖k‖ = g := by simp [k, abs_of_pos hg]
  have waveNorm (t : ℝ) : ‖wave t‖ = 1 := by simp [wave, k, Complex.norm_exp]
  have primNorm (t : ℝ) : ‖prim t‖ = g⁻¹ := by
    simp [prim, waveNorm, hkNorm, one_div]
  have zz (t : ℝ) : 0 < (z t).re := by norm_num [z]
  have d₁ (t : ℝ) : HasDerivAt f (d t) t := by
    have hz : HasDerivAt (fun w : ℂ => (3 / 4 : ℂ) + w * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (3 / 4 : ℂ)
    exact ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (zz t)))).comp (t : ℂ) hz).comp_ofReal
  have d₂ (t : ℝ) : HasDerivAt prim (wave t) t := by
    have he := ((Complex.hasDerivAt_exp (k * (t : ℂ))).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_mul k)).div_const k
    simpa [prim, wave, mul_div_cancel_right₀ _ hk] using he.comp_ofReal
  have cz : Continuous z := by unfold z; fun_prop
  have cd : Continuous d := (cz.inv₀ fun t => fun h => by simpa [h] using zz t).mul continuous_const
  have cw : Continuous wave := by unfold wave; fun_prop
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (d₁ t).continuousAt
  have cp : Continuous prim := continuous_iff_continuousAt.mpr fun t => (d₂ t).continuousAt
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (1 : ℝ)) (b := V) cf.continuousOn cp.continuousOn (fun t _ => d₁ t)
    (fun t _ => d₂ t) (cd.intervalIntegrable 1 V) (cw.intervalIntegrable 1 V)
  have hb₁ : ‖f 1‖ ≤ Real.log 3 + Real.pi := by
    simpa [f, z, show (1 : ℝ) + 2 = 3 by norm_num] using norm_log_three_fourths_add_mul_I_le 1
  have hbV : ‖f V‖ ≤ Real.log (V + 2) + Real.pi := by
    simpa [f, z, abs_of_nonneg (by linarith : 0 ≤ V)] using norm_log_three_fourths_add_mul_I_le V
  have hbound (t : ℝ) (ht : t ∈ Set.Icc 1 V) : ‖d t * prim t‖ ≤ (t * g)⁻¹ := by
    have h₀ : 0 < t := zero_lt_one.trans_le ht.1
    have hnorm : t ≤ ‖z t‖ := by simpa [z] using (Complex.im_le_norm (z t))
    rw [norm_mul, primNorm]
    dsimp only [d]
    rw [norm_mul, norm_inv, norm_I, mul_one, mul_inv_rev, mul_comm]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h₀ hnorm) (inv_nonneg.mpr hg.le)
  have hdiv : IntervalIntegrable (fun t : ℝ => (t * g)⁻¹) volume 1 V := by
    rw [show (fun t : ℝ => (t * g)⁻¹) = (fun t => t⁻¹ * g⁻¹) by ext t; rw [mul_inv_rev, mul_comm]]
    apply ContinuousOn.intervalIntegrable
    refine (continuousOn_inv₀.mono ?_).mul continuousOn_const
    intro t ht
    rw [Set.uIcc_of_le hV] at ht
    exact (zero_lt_one.trans_le ht.1).ne'
  have hrest : ‖∫ t in 1..V, d t * prim t‖ ≤ Real.log V * g⁻¹ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hV).trans ?_
    refine (intervalIntegral.integral_mono_on hV ((cd.mul cp).norm.intervalIntegrable 1 V)
      hdiv hbound).trans_eq ?_
    simp_rw [mul_inv_rev, mul_comm g⁻¹]
    rw [intervalIntegral.integral_mul_const, integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hV), div_one]
  have hlogV : Real.log (V + 2) ≤ Real.log V + Real.log 3 := by
    rw [← Real.log_mul (zero_lt_one.trans_le hV).ne' (by norm_num : (3:ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  change ‖∫ t in 1..V, f t * wave t‖ ≤ _
  rw [e, div_eq_mul_inv]
  calc
    _ ≤ ‖f V * prim V‖ + ‖f 1 * prim 1‖ + ‖∫ t in 1..V, d t * prim t‖ := by
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ((Real.log (V + 2) + Real.pi) + (Real.log 3 + Real.pi) + Real.log V) * g⁻¹ := by
      rw [norm_mul, primNorm, norm_mul, primNorm, add_mul, add_mul]
      gcongr
    _ ≤ _ := by
      gcongr
      linarith [Real.pi_le_four, Real.log_nonneg hV]

/-- The reflected zeta term and the digamma correction remain bounded after cancelling the
growing logarithm in the functional equation. -/
private theorem norm_left_logDeriv_add_log_le (t : ℝ) :
    ‖logDeriv riemannZeta ((-1 / 4 : ℂ) + t * I) +
      Complex.log ((3 / 4 : ℂ) + t * I)‖ ≤ 80 := by
  let s : ℂ := (-1 / 4 : ℂ) + t * I
  let w : ℂ := (3 / 4 : ℂ) + t * I
  have hsw : s + 1 = w := by dsimp [s, w]; ring
  have hs_nat (n : ℕ) : s ≠ -(n : ℂ) := by simpa [s] using leftVertical_ne_intCast t (-n)
  have h_refl : (1 - s).re = 5 / 4 := by simp [s]; ring
  have h_reflected : ‖logDeriv riemannZeta (1 - s)‖ ≤ 64 := by
    have h := norm_logDeriv_riemannZeta_le_of_one_lt_re (z := 1 - s) (by rw [h_refl]; norm_num)
    rw [h_refl, ofReal_div, ofReal_ofNat, ofReal_ofNat] at h
    exact h.trans norm_logDeriv_riemannZeta_five_fourths_le
  have hlog : ‖Complex.log (2 * π)‖ ≤ 7 := by
    have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show (2 * π : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_log hp.le, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.log_pos (by linarith [Real.pi_gt_three]))]
    linarith [Real.log_le_sub_one_of_pos hp, Real.pi_lt_four]
  have hw : 0 < w.re := by simp [w]
  have hw_norm : 3 / 4 ≤ ‖w‖ := by simpa [w] using re_le_norm w
  have hbinet : ‖Complex.digamma w - Complex.log w‖ ≤ 2 := by
    refine (norm_digamma_sub_log_le_two_add_pi_div_four_norm hw).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  have hs_norm : 1 / 4 ≤ ‖s‖ := by
    have h := abs_re_le_norm s
    have hre : s.re = -1 / 4 := by simp [s]
    rw [hre] at h
    norm_num at h ⊢
    exact h
  have hinv : ‖s⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hs_norm
  have htan : ‖(π : ℂ) / 2 * Complex.tan (π * s / 2)‖ ≤ 2 := by
    rw [norm_mul, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_ofNat]
    have ht := (cos_ne_zero_and_norm_tan_le_one_leftVertical t).2
    calc
      _ ≤ Real.pi / 2 * 1 := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := by linarith [Real.pi_lt_four]
  have hfe := logDeriv_riemannZeta_one_sub (leftVertical_ne_intCast t)
    (riemannZeta_leftVertical_ne_zero t)
  have hd := Complex.digamma_apply_add_one s hs_nat
  rw [hsw] at hd
  change ‖logDeriv riemannZeta s + Complex.log w‖ ≤ _
  have heq : logDeriv riemannZeta s + Complex.log w =
      (((-logDeriv riemannZeta (1 - s) + Complex.log (2 * π)) -
        (Complex.digamma w - Complex.log w)) + s⁻¹) +
        (π / 2 * Complex.tan (π * s / 2)) := by
    change logDeriv riemannZeta s = _ at hfe
    rw [hfe]
    linear_combination hd
  rw [heq]
  have h₁ := norm_add_le (-logDeriv riemannZeta (1 - s)) (Complex.log (2 * π))
  have h₂ := norm_sub_le (-logDeriv riemannZeta (1 - s) + Complex.log (2 * π))
    (Complex.digamma w - Complex.log w)
  have h₃ := norm_add_le
    (-logDeriv riemannZeta (1 - s) + Complex.log (2 * π) -
      (Complex.digamma w - Complex.log w)) s⁻¹
  have h₄ := norm_add_le
    (-logDeriv riemannZeta (1 - s) + Complex.log (2 * π) -
      (Complex.digamma w - Complex.log w) + s⁻¹)
    (π / 2 * Complex.tan (π * s / 2))
  rw [norm_neg] at h₁
  linarith

/-- A bound for the finite Landau contour on the line with real part `-1/4`. The
linear term comes from a bounded remainder and the reciprocal frequency term from the
oscillatory logarithm. -/
theorem norm_left_vertical_integral {x V : ℝ} (hx : 1 < x) (hV : 1 ≤ V) :
    ‖∫ t in 1..V, (x : ℂ) ^ ((-1 / 4 : ℂ) + t * I) *
      (-logDeriv riemannZeta ((-1 / 4 : ℂ) + t * I))‖ ≤
      let logBase := Real.log
      x ^ (-1 / 4 : ℝ) * (80 * (V - 1) + 20 * (1 + Real.log V) / logBase x) := by
  let s (t : ℝ) : ℂ := (-1 / 4 : ℂ) + t * I
  let w (t : ℝ) : ℂ := (3 / 4 : ℂ) + t * I
  let wave (t : ℝ) : ℂ := Complex.exp (((Real.log x : ℂ) * I) * t)
  let rest (t : ℝ) : ℂ := logDeriv riemannZeta (s t) + Complex.log (w t)
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hxlog : 0 < Real.log x := Real.log_pos hx
  have hs : Continuous s := by unfold s; fun_prop
  have hw : Continuous w := by unfold w; fun_prop
  have hw_re (t : ℝ) : 0 < (w t).re := by norm_num [w]
  have hwlog : Continuous fun t => Complex.log (w t) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl (hw_re t)))).continuousAt.comp
        hw.continuousAt
  have hwave : Continuous wave := by unfold wave; fun_prop
  have hrest : Continuous rest := by
    refine Continuous.add (continuous_iff_continuousAt.mpr fun t => ?_) hwlog
    have hne : s t ≠ 1 := by simpa [s] using leftVertical_ne_intCast t 1
    have han : AnalyticAt ℂ riemannZeta (s t) :=
      analyticOn_riemannZeta (s t) hne
    rw [show (fun t => logDeriv riemannZeta (s t)) =
      (fun z => deriv riemannZeta z / riemannZeta z) ∘ s by ext; rw [logDeriv_apply]; rfl]
    exact (han.deriv.continuousAt.div han.continuousAt
      (riemannZeta_leftVertical_ne_zero t)).comp hs.continuousAt
  have hwave_norm (t : ℝ) : ‖wave t‖ = 1 := by simp [wave, norm_exp]
  have hpow (t : ℝ) : (x : ℂ) ^ s t =
      ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * wave t := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx₀.ne'), ← ofReal_log hx₀.le]
    have he : (Real.log x : ℂ) * s t =
        ((Real.log x * (-1 / 4) : ℝ) : ℂ) + ((Real.log x : ℂ) * I) * t := by
      push_cast
      dsimp [s]
      ring
    rw [he, exp_add, ← ofReal_exp, ← Real.rpow_def_of_pos hx₀]
  have hsplit (t : ℝ) : (x : ℂ) ^ s t * (-logDeriv riemannZeta (s t)) =
      ((x ^ (-1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.log (w t) * wave t - rest t * wave t) := by
    rw [hpow]
    dsimp [rest]
    ring
  have hl : ‖∫ t in 1..V, Complex.log (w t) * wave t‖ ≤
      20 * (1 + Real.log V) / Real.log x :=
    norm_integral_log_mul_exp_le hxlog hV
  have hr : ‖∫ t in 1..V, rest t * wave t‖ ≤ 80 * (V - 1) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hV)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => rest t * wave t) ?_
    intro t _
    rw [norm_mul, hwave_norm, mul_one]
    exact norm_left_logDeriv_add_log_le t
  change ‖∫ t in 1..V, (x : ℂ) ^ s t * (-logDeriv riemannZeta (s t))‖ ≤ _
  simp_rw [hsplit]
  have hi := intervalIntegral.integral_sub
    ((hwlog.mul hwave).intervalIntegrable (μ := volume) 1 V)
    ((hrest.mul hwave).intervalIntegrable (μ := volume) 1 V)
  simp only [Pi.mul_apply] at hi
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _), hi]
  gcongr
  exact (norm_sub_le _ _).trans (by simpa [add_comm] using add_le_add hl hr)

open Filter
open scoped Topology ComplexConjugate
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

private noncomputable def wave (g u : ℝ) : ℂ :=
  Complex.exp (((g : ℂ) * I) * u)

private noncomputable def average (g H : ℝ) : ℂ :=
  (∫ u in (1 : ℝ)..H, wave g u) / (H : ℂ)

private theorem norm_wave (g u : ℝ) : ‖wave g u‖ = 1 := by
  simp [wave, Complex.norm_exp]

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
    have hgI : (g : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hg) I_ne_zero
    have hlim : Tendsto (fun H : ℝ => (2 / |g|) * H⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0))
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    have hb : ‖∫ u in (1 : ℝ)..H, wave g u‖ ≤ 2 / |g| := by
      change ‖∫ u in (1 : ℝ)..H, Complex.exp (((g : ℂ) * I) * u)‖ ≤ _
      rw [integral_exp_mul_complex hgI, norm_div, norm_mul, norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      apply div_le_div_of_nonneg_right _ (abs_nonneg g)
      exact (norm_sub_le _ _).trans (by
        change ‖wave g H‖ + ‖wave g 1‖ ≤ _
        rw [norm_wave, norm_wave]
        norm_num)
    rw [average, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hb hH.le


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
  have hzero : LandauRightVertical.realMangoldt x⁻¹ = 0 := by
    unfold LandauRightVertical.realMangoldt
    rw [Nat.floor_eq_zero.mpr hInv_lt, Nat.cast_zero, ite_eq_right hInv_pos.ne']
  apply normalized_left_tendsto hx
  have hh := LandauRightVertical.normalized_right_limit (c := 5 / 4) hInv_pos (by norm_num)
  simpa only [hzero, Complex.ofReal_zero, w, Complex.ofReal_div, Complex.ofReal_ofNat,
    logDeriv_apply, neg_div] using hh


end D5.S3.Weil.ZetaExplicit.LandauLeftVertical
