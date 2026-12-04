/- GID: D5/S3/Analytic/Fourier/ChorgeCosineRefutation
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/ChorgeCosineRefutation
   mirror-E: none(waiver:analytic-improper-integrals)
   anchors: [D5/L/AnalyticClosure/chorgedixitkumar2026mittag]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analytic/Fourier/ChorgeCosineRefutation.claim; result=D5/S3/Analytic/Fourier/ChorgeCosineRefutation.result; claim=D5/S3/Analytic/Fourier/ChorgeCosineRefutation.claim
   digest: Refute the printed cosine formula at k=1 and w=1 and establish the corrected formula throughout the right half-plane. -/

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.PSeries

open Asymptotics Filter MeasureTheory Set Complex
open scoped Topology

noncomputable section
namespace D5.S3.Analytic.Fourier.ChorgeCosineRefutation

private def cw (c t : ℝ) : ℂ := Real.cos (c * t)
private def sw (c t : ℝ) : ℂ := Real.sin (c * t)

private theorem norm_cw (c t : ℝ) : ‖cw c t‖ ≤ 1 := by
  simpa only [cw, Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (c * t)

private theorem norm_sw (c t : ℝ) : ‖sw c t‖ ≤ 1 := by
  simpa only [sw, Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (c * t)

private theorem deriv_sw (c t : ℝ) : HasDerivAt (sw c) (cw c t * c) t := by
  have h := (Real.hasDerivAt_sin (c*t)).comp t ((hasDerivAt_id t).const_mul c)
  simpa only [sw, cw, id_eq, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, mul_one, neg_mul,
    Function.comp_apply] using! h.ofReal_comp

private theorem deriv_cw (c t : ℝ) : HasDerivAt (cw c) (-(sw c t * c)) t := by
  have h := (Real.hasDerivAt_cos (c*t)).comp t ((hasDerivAt_id t).const_mul c)
  simpa only [sw, cw, id_eq, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, mul_one, neg_mul,
    Function.comp_apply] using! h.ofReal_comp

private theorem mul_tendsto_zero_of_norm_le_one {f g : ℝ → ℂ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ t, ‖g t‖ ≤ 1) :
    Tendsto (fun t ↦ f t * g t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hf.norm)
  exact Eventually.of_forall fun t ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hg t)

private theorem twiceParts {f f₁ f₂ : ℝ → ℂ} {c : ℝ} (hc : c ≠ 0)
    (h₀ : ∀ t, HasDerivAt f (f₁ t) t) (h₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (h₂ : Continuous f₂) (hi : IntegrableOn f₂ (Ioi (0 : ℝ)))
    (ht₀ : Tendsto f atTop (𝓝 0)) (ht₁ : Tendsto f₁ atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t * cw c t) atTop
      (𝓝 (-((f₁ 0 + ∫ t in Ioi (0 : ℝ), f₂ t * cw c t) / (c : ℂ)^2))) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (h₀ t).continuousAt
  have cf₁ : Continuous f₁ := continuous_iff_continuousAt.mpr fun t ↦ (h₁ t).continuousAt
  have ccos : Continuous (cw c) :=
    continuous_iff_continuousAt.mpr fun t ↦ (deriv_cw c t).continuousAt
  have csin : Continuous (sw c) :=
    continuous_iff_continuousAt.mpr fun t ↦ (deriv_sw c t).continuousAt
  have hi' : IntegrableOn (fun t ↦ f₂ t * cw c t) (Ioi (0 : ℝ)) := by
    apply hi.norm.mono' (h₂.mul ccos).aestronglyMeasurable
    exact Eventually.of_forall fun t ↦ by
      change ‖f₂ t * cw c t‖ ≤ ‖f₂ t‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_cw c t)
  have finite (T : ℝ) :
      (∫ t in (0 : ℝ)..T, f t * cw c t) =
        (f T * sw c T * c + f₁ T * cw c T - f₁ 0 -
          (∫ t in (0 : ℝ)..T, f₂ t * cw c t)) / (c : ℂ)^2 := by
    have hfirst := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := T) (fun t _ ↦ h₀ t) (fun t _ ↦ deriv_sw c t)
      (cf₁.intervalIntegrable _ _) ((ccos.mul_const (c : ℂ)).intervalIntegrable _ _)
    have hsecond := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := T) (fun t _ ↦ h₁ t) (fun t _ ↦ deriv_cw c t)
      (h₂.intervalIntegrable _ _)
      ((csin.mul_const (c : ℂ)).neg.intervalIntegrable _ _)
    simp only [← mul_assoc, intervalIntegral.integral_mul_const, sw, mul_zero, Real.sin_zero,
      ofReal_zero, sub_zero] at hfirst
    simp only [mul_neg, ← mul_assoc, intervalIntegral.integral_neg,
      intervalIntegral.integral_mul_const, cw, mul_zero, Real.cos_zero, ofReal_one, mul_one,
      sw] at hsecond
    change (∫ t in (0 : ℝ)..T, f t * cw c t) * (c : ℂ) =
      f T * sw c T - (∫ t in (0 : ℝ)..T, f₁ t * sw c t) at hfirst
    change -((∫ t in (0 : ℝ)..T, f₁ t * sw c t) * (c : ℂ)) =
      f₁ T * cw c T - f₁ 0 - (∫ t in (0 : ℝ)..T, f₂ t * cw c t) at hsecond
    apply (eq_div_iff (pow_ne_zero _ (ofReal_ne_zero.mpr hc))).mpr
    linear_combination (c : ℂ) * hfirst + hsecond
  have lim₀ := (mul_tendsto_zero_of_norm_le_one ht₀ (norm_sw c)).mul_const (c : ℂ)
  have lim₁ := mul_tendsto_zero_of_norm_le_one ht₁ (norm_cw c)
  have lim₂ := intervalIntegral_tendsto_integral_Ioi 0 hi' tendsto_id
  have h := (((lim₀.add lim₁).sub_const (f₁ 0)).sub lim₂).div_const ((c : ℂ)^2)
  have hl : ((0 : ℂ) * (c : ℂ) + 0 - f₁ 0 -
      (∫ t in Ioi (0 : ℝ), f₂ t * cw c t)) / (c : ℂ)^2 =
      -((f₁ 0 + ∫ t in Ioi (0 : ℝ), f₂ t * cw c t) / (c : ℂ)^2) := by
    ring
  rw [hl] at h
  exact h.congr (fun T ↦ (finite T).symm)

private def exponent (z : ℂ) : ℂ := -(2 * z + 1)

private def logPower (x : ℂ) : ℂ := -2 * Complex.log x

private def powerKernel (j k : ℕ) (z x : ℂ) : ℂ :=
  logPower x ^ k * x ^ (exponent z - (j : ℂ))

private def shifted (a : ℂ) (t : ℝ) : ℂ := (t : ℂ) + a

private theorem shifted_slit {a : ℂ} (ha : a.im ≠ 0) (t : ℝ) :
    shifted a t ∈ Complex.slitPlane :=
  Or.inr (by simpa [shifted] using ha)

private theorem parameter_exponent (z : ℂ) (j : ℕ) :
    HasDerivAt (fun y : ℂ ↦ exponent y - (j : ℂ)) (-2) z := by
  simpa [exponent] using (((hasDerivAt_id z).const_mul (2 : ℂ)).add_const 1).neg.sub_const (j : ℂ)

private theorem parameter_powerKernel (j k : ℕ) (z : ℂ) {x : ℂ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ powerKernel j k y x) (powerKernel j (k+1) z x) z := by
  convert ((parameter_exponent z j).const_cpow (Or.inl hx)).const_mul
    (logPower x ^ k) using 1
  · rfl
  simp only [powerKernel, pow_succ, logPower]
  ring

private theorem spatial_powerKernel (a : ℂ) (ha : a.im ≠ 0) (j k : ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u ↦ powerKernel j k z (shifted a u))
      ((exponent z - (j : ℂ)) * powerKernel (j+1) k z (shifted a t) -
        2 * (k : ℂ) * powerKernel (j+1) (k-1) z (shifted a t)) t := by
  let x := shifted a t
  have hx : x ∈ slitPlane := shifted_slit ha t
  have hn : x ≠ 0 := slitPlane_ne_zero hx
  have he : HasDerivAt (fun u : ℂ ↦ u + a) 1 (t : ℂ) := (hasDerivAt_id _).add_const _
  have hp := (he.cpow_const (c := exponent z - (j : ℂ)) hx).comp_ofReal
  have hl := ((Complex.hasDerivAt_log hx).comp (t : ℂ) he).comp_ofReal.const_mul (-2 : ℂ)
  have hpow : x ^ (exponent z - (j : ℂ) - 1) =
      x ^ (exponent z - (↑(j+1) : ℂ)) := by
    congr 1
    push_cast
    ring
  have hmul : x⁻¹ * x ^ (exponent z - (j : ℂ)) =
      x ^ (exponent z - (j : ℂ) - 1) := by
    rw [Complex.cpow_sub (exponent z - (j : ℂ)) (1 : ℂ) hn, Complex.cpow_one, div_eq_mul_inv, mul_comm]
  have h := (hl.pow k).mul hp
  convert h using 1
  · rfl
  change (exponent z - (j : ℂ)) * _ - 2 * (k : ℂ) * _ =
    _ * _ * _ * _ + _ * ((exponent z - (j : ℂ)) * x ^ (exponent z - (j : ℂ) - 1) * 1)
  simp only [powerKernel, shifted]
  change (exponent z - (j : ℂ)) * (logPower x ^ k * _) -
    2 * (k : ℂ) * (logPower x ^ (k-1) * _) =
    (k : ℂ) * logPower x ^ (k-1) * (-2 * (x⁻¹ * 1)) *
        x ^ (exponent z - (j : ℂ)) +
      logPower x ^ k * ((exponent z - (j : ℂ)) * x ^ (exponent z - (j : ℂ) - 1) * 1)
  dsimp [x, shifted] at hpow hmul ⊢
  rw [← hpow]
  rw [← hmul]
  ring

private def firstKernel (k : ℕ) (z x : ℂ) : ℂ :=
  exponent z * powerKernel 1 k z x - 2 * (k : ℂ) * powerKernel 1 (k-1) z x

private def secondKernel (k : ℕ) (z x : ℂ) : ℂ :=
  exponent z * (exponent z - 1) * powerKernel 2 k z x -
    2 * (k : ℂ) * (2 * exponent z - 1) * powerKernel 2 (k-1) z x +
      4 * (k : ℂ) * ((k : ℂ) - 1) * powerKernel 2 (k-2) z x

private theorem spatial_firstKernel (a : ℂ) (ha : a.im ≠ 0) (k : ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u ↦ firstKernel k z (shifted a u)) (secondKernel k z (shifted a t)) t := by
  have h := ((spatial_powerKernel a ha 1 k z t).const_mul (exponent z)).sub
    ((spatial_powerKernel a ha 1 (k-1) z t).const_mul (2 * (k : ℂ)))
  convert h using 1
  · rfl
  simp only [secondKernel, Nat.reduceAdd, Nat.cast_one, Nat.sub_sub]
  cases k with
  | zero => simp [mul_assoc]
  | succ n =>
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    ring

private theorem parameter_firstKernel (k : ℕ) (z : ℂ) {x : ℂ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ firstKernel k y x) (firstKernel (k+1) z x) z := by
  have he : HasDerivAt exponent (-2) z := by simpa using parameter_exponent z 0
  have h := (he.mul (parameter_powerKernel 1 k z hx)).sub
    ((parameter_powerKernel 1 (k-1) z hx).const_mul (2 * (k : ℂ)))
  convert h using 1
  · rfl
  cases k <;> simp [firstKernel, Nat.cast_succ] <;> ring

private theorem parameter_secondKernel (k : ℕ) (z : ℂ) {x : ℂ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ secondKernel k y x) (secondKernel (k+1) z x) z := by
  have he : HasDerivAt exponent (-2) z := by simpa using parameter_exponent z 0
  have h := (((he.mul (he.sub_const 1)).mul (parameter_powerKernel 2 k z hx)).sub
    ((((he.const_mul 2).sub_const 1).mul (parameter_powerKernel 2 (k-1) z hx)).const_mul
      (2 * (k : ℂ)))).add
    ((parameter_powerKernel 2 (k-2) z hx).const_mul (4 * (k : ℂ) * ((k : ℂ) - 1)))
  convert h using 1
  · funext y
    simp only [secondKernel, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  cases k with
  | zero =>
    simp [secondKernel, Pi.mul_apply]
    ring
  | succ n =>
    cases n <;> simp [secondKernel, Nat.cast_succ, Pi.mul_apply] <;> ring

private theorem continuous_powerKernel (a : ℂ) (ha : a.im ≠ 0) (j k : ℕ) :
    Continuous (fun p : ℂ × ℝ ↦ powerKernel j k p.1 (shifted a p.2)) := by
  rw [continuous_iff_continuousAt]
  intro p
  have ht : Continuous (shifted a) := continuous_ofReal.add_const _
  have hs := (ht.comp continuous_snd).continuousAt (x := p)
  have hx := shifted_slit ha p.2
  have hlog : ContinuousAt (fun q : ℂ × ℝ ↦ Complex.log (shifted a q.2)) p := by
    have ho : ContinuousAt Complex.log ((shifted a ∘ Prod.snd) p) :=
      (Complex.hasDerivAt_log hx).continuousAt
    exact ho.comp hs
  have he : Continuous (fun p : ℂ × ℝ ↦ exponent p.1 - (j : ℂ)) := by
    unfold exponent
    fun_prop
  have hc := hs.cpow he.continuousAt hx
  exact ((hlog.const_mul _).pow _).mul hc

private theorem continuous_firstKernel (a : ℂ) (ha : a.im ≠ 0) (k : ℕ) :
    Continuous (fun p : ℂ × ℝ ↦ firstKernel k p.1 (shifted a p.2)) := by
  have he : Continuous (fun p : ℂ × ℝ ↦ exponent p.1) := by unfold exponent; fun_prop
  exact (he.mul (continuous_powerKernel a ha 1 k)).sub
    ((continuous_powerKernel a ha 1 (k-1)).const_mul _)

private theorem continuous_secondKernel (a : ℂ) (ha : a.im ≠ 0) (k : ℕ) :
    Continuous (fun p : ℂ × ℝ ↦ secondKernel k p.1 (shifted a p.2)) := by
  have he : Continuous (fun p : ℂ × ℝ ↦ exponent p.1) := by unfold exponent; fun_prop
  convert (((he.mul (he.sub (continuous_const (y := (1 : ℂ))))).mul
    (continuous_powerKernel a ha 2 k)).sub
    ((((he.const_mul 2).sub (continuous_const (y := (1 : ℂ)))).mul
      (continuous_powerKernel a ha 2 (k-1))).const_mul (2 * (k : ℂ)))).add
    ((continuous_powerKernel a ha 2 (k-2)).const_mul (4 * (k : ℂ) * ((k : ℂ) - 1))) using 1
  funext p
  simp only [secondKernel, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  ring

private theorem norm_logPower_le {x : ℂ} (hx : 1 ≤ ‖x‖) :
    ‖logPower x‖ ≤ 2 * (Real.log ‖x‖ + Real.pi) := by
  have hsplit : Complex.log x =
      (Real.log ‖x‖ : ℂ) + (Complex.arg x : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have hlog : ‖Complex.log x‖ ≤ Real.log ‖x‖ + Real.pi := by
    rw [hsplit]
    apply (norm_add_le _ _).trans
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
    rw [abs_of_nonneg (Real.log_nonneg hx)]
    exact add_le_add_right (Complex.abs_arg_le_pi x) _
  simpa [logPower, norm_mul] using mul_le_mul_of_nonneg_left hlog (by norm_num : 0 ≤ (2 : ℝ))

private theorem logPower_tail (k : ℕ) :
    ∀ᶠ r : ℝ in atTop, (2 * (Real.log r + Real.pi)) ^ k ≤ r ^ (1/4 : ℝ) := by
  by_cases hk : k = 0
  · subst k
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    simpa using Real.one_le_rpow hr (by norm_num : (0 : ℝ) ≤ 1/4)
  let δ : ℝ := (1/4) / k
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hlog := isLittleO_log_rpow_atTop hδ
  have hconst : (fun _ : ℝ ↦ Real.pi) =o[atTop] (fun r : ℝ ↦ r ^ δ) :=
    isLittleO_const_left.2 (Or.inr (by
      apply (tendsto_rpow_atTop hδ).congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact (Real.norm_of_nonneg (Real.rpow_nonneg hr _)).symm))
  have hp := ((hlog.add hconst).const_mul_left (2 : ℝ)).pow (Nat.pos_of_ne_zero hk)
  filter_upwards [hp.bound (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop (1 : ℝ)]
    with r hr h1
  have hδk : δ * (k : ℝ) = 1/4 := by
    dsimp [δ]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk)
  have hcast : (r ^ δ) ^ k = r ^ (1/4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ r), hδk]
  have hr0 : 0 ≤ r := by linarith
  have hL := Real.log_nonneg h1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity :
      0 ≤ 2 * (Real.log r + Real.pi)) k),
    hcast, abs_of_nonneg (Real.rpow_nonneg hr0 (1/4 : ℝ)), one_mul] using hr

private theorem shifted_norm_tendsto (a : ℂ) :
    Tendsto (fun t : ℝ ↦ ‖shifted a t‖) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [eventually_ge_atTop (b-a.re)] with t ht
  have h := Complex.re_le_norm (shifted a t)
  change b ≤ ‖(t : ℂ) + a‖
  simp only [shifted, Complex.add_re, Complex.ofReal_re] at h
  linarith

private theorem tail_powerKernel (a : ℂ) (ha : a.im ≠ 0) (j k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ 1/8 →
      ‖powerKernel j k z (shifted a t)‖ ≤
        Real.exp Real.pi * (t / 2) ^ (-(j : ℝ) - 1/2) := by
  filter_upwards [(shifted_norm_tendsto a).eventually (logPower_tail k),
    (shifted_norm_tendsto a).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (max 2 (-2 * a.re))] with t ht hnorm hlarge z hz
  let x := shifted a t
  let q := exponent z - (j : ℂ)
  have htpos : 0 < t / 2 := by have := le_trans (le_max_left (2 : ℝ) _) hlarge; linarith
  have htcomp : t / 2 ≤ ‖x‖ := by
    have hre := Complex.re_le_norm x
    change (shifted a t).re ≤ ‖x‖ at hre
    have hh := le_trans (le_max_right (2 : ℝ) _) hlarge
    simp [shifted] at hre
    linarith
  have hlog : ‖logPower x‖ ^ k ≤ ‖x‖ ^ (1/4 : ℝ) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_logPower_le hnorm) _).trans ht
  have hqr : q.re ≤ -(j : ℝ) - 3/4 := by
    have hr := (Complex.abs_re_le_norm z).trans hz
    have hl := neg_le_of_abs_le hr
    simp [q, exponent, Complex.mul_re]
    linarith
  have hqi : |q.im| ≤ 1 := by
    have him := (Complex.abs_im_le_norm z).trans hz
    have heq : q.im = -2 * z.im := by simp [q, exponent, Complex.mul_im]
    rw [heq, abs_mul, abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)]
    linarith
  have harg : -(Complex.arg x * q.im) ≤ Real.pi := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact (mul_le_mul (Complex.abs_arg_le_pi x) hqi (abs_nonneg _) Real.pi_pos.le).trans_eq
      (mul_one _)
  rw [powerKernel, norm_mul, norm_pow, Complex.norm_cpow_of_ne_zero
    (slitPlane_ne_zero (shifted_slit ha t))]
  change ‖logPower x‖ ^ k * (‖x‖ ^ q.re / Real.exp (Complex.arg x * q.im)) ≤ _
  rw [div_eq_mul_inv, ← Real.exp_neg]
  calc
    _ ≤ ‖x‖ ^ (1/4 : ℝ) *
        (‖x‖ ^ (-(j : ℝ) - 3/4) * Real.exp Real.pi) := by
      exact mul_le_mul hlog
        (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hnorm hqr)
          (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _))
        (by positivity) (by positivity)
    _ = Real.exp Real.pi * ‖x‖ ^ (-(j : ℝ) - 1/2) := by
      rw [← mul_assoc, ← Real.rpow_add (by linarith : 0 < ‖x‖)]
      rw [mul_comm]
      congr 1
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Real.rpow_le_rpow_of_nonpos htpos htcomp (by have := Nat.cast_nonneg (α := ℝ) j; linarith)

private theorem exponent_bound (z : ℂ) (hz : ‖z‖ ≤ 1/8) :
    ‖exponent z‖ ≤ 2 := by
  rw [exponent, norm_neg]
  apply (norm_add_le _ _).trans
  simp
  linarith

private theorem tail_firstKernel (a : ℂ) (ha : a.im ≠ 0) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ 1/8 →
      ‖firstKernel k z (shifted a t)‖ ≤
        (2 + 2 * k) * Real.exp Real.pi * (t / 2) ^ (-(1 : ℝ) - 1/2) := by
  filter_upwards [tail_powerKernel a ha 1 k, tail_powerKernel a ha 1 (k-1)]
    with t h₀ h₁ z hz
  rw [firstKernel]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, norm_natCast, Complex.norm_ofNat]
  calc
    _ ≤ 2 * (Real.exp Real.pi * (t / 2) ^ (-(1 : ℝ) - 1/2)) +
        (2 * k) * (Real.exp Real.pi * (t / 2) ^ (-(1 : ℝ) - 1/2)) :=
      add_le_add (mul_le_mul (exponent_bound z hz) (by simpa using h₀ z hz)
        (norm_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_left (by simpa using h₁ z hz) (by positivity))
    _ = _ := by ring

private theorem tail_secondKernel (a : ℂ) (ha : a.im ≠ 0) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ 1/8 →
      ‖secondKernel k z (shifted a t)‖ ≤
        (6 + 10 * k + 4 * k * ((k : ℝ) + 1)) * Real.exp Real.pi *
          (t / 2) ^ (-(2 : ℝ) - 1/2) := by
  filter_upwards [tail_powerKernel a ha 2 k, tail_powerKernel a ha 2 (k-1),
    tail_powerKernel a ha 2 (k-2)] with t h₀ h₁ h₂ z hz
  have hq := exponent_bound z hz
  have h₃ : ‖exponent z - 1‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    simp
    linarith
  have h₅ : ‖2 * exponent z - 1‖ ≤ 5 := by
    apply (norm_sub_le _ _).trans
    simp
    linarith
  have hk : ‖(k : ℂ) - 1‖ ≤ (k : ℝ) + 1 := by simpa using norm_sub_le (k : ℂ) 1
  let b := Real.exp Real.pi * (t / 2) ^ (-(2 : ℝ) - 1/2)
  rw [secondKernel]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  simp only [norm_mul, norm_natCast, Complex.norm_ofNat]
  calc
    _ ≤ 2 * 3 * b + 2 * k * 5 * b + 4 * k * ((k : ℝ) + 1) * b := by
      gcongr <;> first
        | simpa [b] using h₀ z hz
        | simpa [b] using h₁ z hz
        | simpa [b] using h₂ z hz
    _ = _ := by dsimp [b]; ring

private def parameterDisk : Set ℂ := Metric.ball 0 (1/8)

private theorem mem_parameterDisk_norm {z : ℂ} (hz : z ∈ parameterDisk) :
    ‖z‖ < 1/8 := by simpa [parameterDisk, Metric.mem_ball, dist_zero_right] using hz

private theorem secondKernel_majorant (a : ℂ) (ha : a.im ≠ 0) (k : ℕ) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ t ∈ Ioi (0 : ℝ), ∀ z : ℂ, ‖z‖ ≤ 1/8 →
        ‖secondKernel k z (shifted a t)‖ ≤ b t := by
  let C : ℝ := (6 + 10 * k + 4 * k * ((k : ℝ) + 1)) * Real.exp Real.pi
  obtain ⟨r, hr⟩ := eventually_atTop.mp (tail_secondKernel a ha k)
  let R := max 1 r
  have hR : 1 ≤ R := le_max_left _ _
  have htail (t : ℝ) (ht : R ≤ t) := hr t ((le_max_right _ _).trans ht)
  have hc : IsCompact ((Metric.closedBall (0 : ℂ) (1/8)) ×ˢ Icc 0 R) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hcont := (continuous_secondKernel a ha k).norm
  obtain ⟨B, hB⟩ := hc.bddAbove_image hcont.continuousOn
  let g : ℝ → ℝ := fun t ↦ C * (t / 2) ^ (-(2 : ℝ) - 1/2)
  let b : ℝ → ℝ := fun t ↦ if t ≤ R then B else g t
  have hg : IntegrableOn g (Ioi R) := by
    apply Integrable.const_mul
    have hi := integrableOn_Ioi_rpow_of_lt (a := (-(2 : ℝ) - 1/2)) (c := R / 2)
      (by norm_num) (by linarith)
    rw [show R / 2 = R * (1/2) by ring] at hi
    simpa only [IntegrableOn, div_eq_mul_inv, one_mul] using
      (integrableOn_Ioi_comp_mul_right_iff (fun x ↦ x ^ (-(2 : ℝ) - 1/2)) R
        (show (0 : ℝ) < 1/2 by norm_num)).2 hi
  refine ⟨b, ?_, ?_⟩
  · have hsplit : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := by
      ext t
      simp only [mem_union, mem_Ioi, mem_Ioc]
      constructor
      · intro ht
        by_cases h : t ≤ R
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · linarith
    rw [hsplit, integrableOn_union]
    constructor
    · apply (integrableOn_const (C := B) (measure_Ioc_lt_top.ne)).congr_fun
      · intro t ht
        simp [b, ht.2]
      · exact measurableSet_Ioc
    · exact hg.congr_fun (fun t ht ↦ by simp [b, not_le.mpr (mem_Ioi.mp ht)]) measurableSet_Ioi
  · intro t ht z hz
    by_cases hs : t ≤ R
    · rw [show b t = B by simp [b, hs]]
      apply hB
      exact ⟨(z, t), ⟨by simpa using hz, ⟨le_of_lt ht, hs⟩⟩, rfl⟩
    · simpa [b, hs, g, C] using htail t (le_of_not_ge hs) z hz

private theorem powerKernel_tendsto (a : ℂ) (ha : a.im ≠ 0) (k : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1/8) :
    Tendsto (fun t ↦ powerKernel 0 k z (shifted a t)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun t : ℝ ↦ t / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hd := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/2 by norm_num)).comp h
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((tail_powerKernel a ha 0 k).mono fun t ht ↦ by simpa using ht z hz)
  simpa [Function.comp_def] using hd.const_mul (Real.exp Real.pi)

private theorem firstKernel_tendsto (a : ℂ) (ha : a.im ≠ 0) (k : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1/8) :
    Tendsto (fun t ↦ firstKernel k z (shifted a t)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun t : ℝ ↦ t / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hd := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 + 1/2 by norm_num)).comp h
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((tail_firstKernel a ha k).mono fun t ht ↦ ht z hz)
  simpa [Function.comp_def, ← neg_add'] using
    hd.const_mul ((2 + 2 * (k : ℝ)) * Real.exp Real.pi)

private def frequency (n : ℕ) : ℝ := (2 * Real.pi) * ((n : ℝ) + 1)

private theorem frequency_pos (n : ℕ) : 0 < frequency n := by
  unfold frequency
  positivity

private def regularized (a : ℂ) (k : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  -((firstKernel k z (shifted a 0) +
       ∫ t in Ioi (0 : ℝ), secondKernel k z (shifted a t) * cw (frequency n) t) /
     (frequency n : ℂ) ^ 2)

private theorem shifted_limit (a : ℂ) (ha : a.im ≠ 0) (k : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1/8) (n : ℕ) :
    Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
        powerKernel 0 k z (shifted a t) * cw (frequency n) t)
      atTop (𝓝 (regularized a k z n)) := by
  have hpair : Continuous (fun t : ℝ ↦ (z, t)) := continuous_const.prodMk continuous_id
  have hc : Continuous (fun t : ℝ ↦ secondKernel k z (shifted a t)) := by
    have hh := (continuous_secondKernel a ha k).comp hpair
    simpa only [Function.comp_def] using! hh
  obtain ⟨b, hb, hbound⟩ := secondKernel_majorant a ha k
  have hi : IntegrableOn (fun t ↦ secondKernel k z (shifted a t)) (Ioi (0 : ℝ)) :=
    hb.mono' hc.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hbound t ht z hz)
  unfold regularized
  refine twiceParts (f := fun t ↦ powerKernel 0 k z (shifted a t))
    (f₁ := fun t ↦ firstKernel k z (shifted a t))
    (f₂ := fun t ↦ secondKernel k z (shifted a t))
    (ne_of_gt (frequency_pos n)) ?_ (spatial_firstKernel a ha k z) hc hi
    (powerKernel_tendsto a ha k z hz) (firstKernel_tendsto a ha k z hz)
  intro t
  simpa [firstKernel] using! spatial_powerKernel a ha 0 k z t

private theorem second_integral_parameter (a : ℂ) (ha : a.im ≠ 0) (k n : ℕ)
    (z : ℂ) (hz : z ∈ parameterDisk) :
    HasDerivAt
      (fun y ↦ ∫ t in Ioi (0 : ℝ), secondKernel k y (shifted a t) * cw (frequency n) t)
      (∫ t in Ioi (0 : ℝ), secondKernel (k+1) z (shifted a t) * cw (frequency n) t) z := by
  obtain ⟨b₀, hb₀, h₀⟩ := secondKernel_majorant a ha k
  obtain ⟨b₁, hb₁, h₁⟩ := secondKernel_majorant a ha (k+1)
  have hcos : Continuous (cw (frequency n)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (deriv_cw _ t).continuousAt
  have hcont (j : ℕ) (y : ℂ) :
      Continuous (fun t ↦ secondKernel j y (shifted a t) * cw (frequency n) t) :=
    ((continuous_secondKernel a ha j).comp
      (continuous_const.prodMk (continuous_id : Continuous (id : ℝ → ℝ)))).mul hcos
  have hnorm (j : ℕ) (y : ℂ) (t : ℝ) :
      ‖secondKernel j y (shifted a t) * cw (frequency n) t‖ ≤
        ‖secondKernel j y (shifted a t)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_cw _ _)
  have hDisk : parameterDisk ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
  have hi : IntegrableOn (fun t ↦ secondKernel k z (shifted a t) * cw (frequency n) t)
      (Ioi (0 : ℝ)) :=
    hb₀.mono' (hcont k z).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono
        fun t ht ↦ (hnorm k z t).trans (h₀ t ht z (mem_parameterDisk_norm hz).le))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hDisk
    (Eventually.of_forall fun y ↦ (hcont k y).aestronglyMeasurable)
    hi (hcont (k+1) z).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht y hy ↦
      (hnorm (k+1) y t).trans (h₁ t ht y (mem_parameterDisk_norm hy).le))
    hb₁ (Eventually.of_forall fun t y _ ↦
      (parameter_secondKernel k y (slitPlane_ne_zero (shifted_slit ha t))).mul_const _)).2

private theorem parameter_regularized (a : ℂ) (ha : a.im ≠ 0) (k n : ℕ)
    (z : ℂ) (hz : z ∈ parameterDisk) :
    HasDerivAt (fun y ↦ regularized a k y n) (regularized a (k+1) z n) z := by
  have h₁ := parameter_firstKernel k z (slitPlane_ne_zero (shifted_slit ha 0))
  have h₂ := second_integral_parameter a ha k n z hz
  exact (((h₁.add h₂).div_const _).neg)

private theorem regularized_majorant (a : ℂ) (ha : a.im ≠ 0) (k : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n z, z ∈ parameterDisk → ‖regularized a k z n‖ ≤ u n := by
  obtain ⟨b, hb, hbound⟩ := secondKernel_majorant a ha k
  have hc : Continuous (fun z ↦ ‖firstKernel k z (shifted a 0)‖) :=
    ((continuous_firstKernel a ha k).comp (continuous_id.prodMk continuous_const)).norm
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (1/8)).bddAbove_image hc.continuousOn
  let C := B + ∫ t in Ioi (0 : ℝ), b t
  let u := fun n : ℕ ↦ C / (frequency n) ^ 2
  have hinv : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n ↦ ((n : ℝ) ^ 2)⁻¹) 1).2
        (Real.summable_nat_pow_inv.mpr (show 1 < (2 : ℕ) by decide))
  have hu : Summable u := by
    convert hinv.mul_left (C / (2 * Real.pi) ^ 2) using 1
    funext n
    simp only [u, frequency, mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  refine ⟨u, hu, fun n z hz ↦ ?_⟩
  rw [regularized, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (frequency_pos n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact hB ⟨z, by simpa using (mem_parameterDisk_norm hz).le, rfl⟩
  · apply norm_integral_le_of_norm_le hb
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_cw _ _)).trans
      (hbound t ht z (mem_parameterDisk_norm hz).le)

private def regularizedSum (a : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, regularized a k z n

private theorem regularized_summable (a : ℂ) (ha : a.im ≠ 0) (k : ℕ) (z : ℂ)
    (hz : z ∈ parameterDisk) : Summable (regularized a k z) := by
  obtain ⟨u, hu, h⟩ := regularized_majorant a ha k
  exact Summable.of_norm_bounded hu fun n ↦ h n z hz

private theorem parameter_regularizedSum (a : ℂ) (ha : a.im ≠ 0) (k : ℕ) (z : ℂ)
    (hz : z ∈ parameterDisk) :
    HasDerivAt (regularizedSum a k) (regularizedSum a (k+1) z) z := by
  obtain ⟨u, hu, hb⟩ := regularized_majorant a ha (k+1)
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (parameter_regularized a ha k) hb hz
    (regularized_summable a ha k z hz) hz

/-- The (n+1)-st cosine integral, as a limit of finite interval integrals. -/
def cosineIntegral (n : ℕ) (f : ℝ → ℂ) : ℂ :=
  limUnder atTop (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t * cw (frequency n) t)

/-- The series of the separately evaluated cosine integrals. -/
def cosineSeries (f : ℝ → ℂ) : ℂ := ∑' n : ℕ, cosineIntegral n f

/-- The two principal complex powers in the left-hand side of (5.8). -/
def powerPair (w z : ℂ) (t : ℝ) : ℂ :=
  1 / ((t : ℂ) - I * w) ^ (2 * z + 1) + 1 / ((t : ℂ) + I * w) ^ (2 * z + 1)

/-- The two principal logarithmic powers in the right-hand side of (5.8). -/
def logPair (k : ℕ) (w : ℂ) (t : ℝ) : ℂ :=
  Complex.log ((t : ℂ) - I * w) ^ k / ((t : ℂ) - I * w) +
    Complex.log ((t : ℂ) + I * w) ^ k / ((t : ℂ) + I * w)

/-- The additional term printed in (5.8), with the integer exponent (k-2). -/
def printedCorrection (k : ℕ) (w : ℂ) : ℂ :=
  (-2 : ℂ) ^ ((k : ℤ) - 2) / (I * w) *
    (Complex.log (-(I * w)) ^ k - Complex.log (I * w) ^ k)

/-- The left-hand side of (5.8), taking the complex derivative before its limit. -/
def printedLeft (k : ℕ) (w : ℂ) : ℂ :=
  limUnder (𝓝[≠] (0 : ℂ)) (iteratedDeriv k (fun z ↦ cosineSeries (powerPair w z)))

/-- The right-hand side of the published formula. -/
def printedRight (k : ℕ) (w : ℂ) : ℂ :=
  (-2 : ℂ) ^ k * cosineSeries (logPair k w) + printedCorrection k w

/-- The quantified assertion of Corollary 5.3. -/
def claim : Prop := ∀ (k : ℕ) (w : ℝ), 0 < w → printedLeft k w = printedRight k w

private theorem left_shift_im {w : ℂ} (hw : 0 < w.re) : (-(I * w)).im ≠ 0 := by
  simpa [mul_im] using hw.ne'

private theorem right_shift_im {w : ℂ} (hw : 0 < w.re) : (I * w).im ≠ 0 := by
  simpa [mul_im] using hw.ne'

private def pairKernel (k : ℕ) (w z : ℂ) (t : ℝ) : ℂ :=
  powerKernel 0 k z (shifted (-(I*w)) t) + powerKernel 0 k z (shifted (I*w) t)

private theorem pairKernel_zero_order (w z : ℂ) : pairKernel 0 w z = powerPair w z := by
  funext t
  simp only [pairKernel, powerKernel, exponent, shifted, pow_zero, Nat.cast_zero,
    one_mul, powerPair, sub_eq_add_neg, one_div, neg_zero, add_zero, Complex.cpow_neg]

private theorem pairKernel_zero_parameter (k : ℕ) (w : ℂ) :
    pairKernel k w 0 = fun t ↦ (-2 : ℂ)^k * logPair k w t := by
  funext t
  simp [pairKernel, powerKernel, exponent, shifted, sub_eq_add_neg, logPower,
    logPair, Complex.cpow_neg_one, div_eq_mul_inv]
  ring

private theorem pair_limits (k : ℕ) {w z : ℂ} (hw : 0 < w.re) (hz : z ∈ parameterDisk)
    (n : ℕ) :
    Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, pairKernel k w z t * cw (frequency n) t) atTop
      (𝓝 (regularized (-(I*w)) k z n + regularized (I*w) k z n)) := by
  have h := (shifted_limit (-(I*w)) (left_shift_im hw) k z (mem_parameterDisk_norm hz).le n).add
    (shifted_limit (I*w) (right_shift_im hw) k z (mem_parameterDisk_norm hz).le n)
  apply h.congr
  intro T
  simp only [pairKernel, add_mul]
  rw [intervalIntegral.integral_add]
  · exact (((continuous_powerKernel (-(I*w)) (left_shift_im hw) 0 k).comp
      (continuous_const.prodMk (continuous_id : Continuous (id : ℝ → ℝ)))).mul
        (continuous_iff_continuousAt.mpr fun t ↦ (deriv_cw _ t).continuousAt)).intervalIntegrable _ _
  · exact (((continuous_powerKernel (I*w) (right_shift_im hw) 0 k).comp
      (continuous_const.prodMk (continuous_id : Continuous (id : ℝ → ℝ)))).mul
        (continuous_iff_continuousAt.mpr fun t ↦ (deriv_cw _ t).continuousAt)).intervalIntegrable _ _

private theorem pair_summable (k : ℕ) {w z : ℂ} (hw : 0 < w.re) (hz : z ∈ parameterDisk) :
    Summable (fun n ↦ cosineIntegral n (pairKernel k w z)) := by
  have he (n : ℕ) := (pair_limits k hw hz n).limUnder_eq
  simpa only [cosineIntegral, he] using
    (regularized_summable (-(I*w)) (left_shift_im hw) k z hz).add
      (regularized_summable (I*w) (right_shift_im hw) k z hz)

private theorem pair_series (k : ℕ) {w z : ℂ} (hw : 0 < w.re) (hz : z ∈ parameterDisk) :
    cosineSeries (pairKernel k w z) =
      regularizedSum (-(I*w)) k z + regularizedSum (I*w) k z := by
  have he (n : ℕ) : cosineIntegral n (pairKernel k w z) =
      regularized (-(I*w)) k z n + regularized (I*w) k z n :=
    (pair_limits k hw hz n).limUnder_eq
  simp only [cosineSeries, he, regularizedSum]
  exact (regularized_summable (-(I*w)) (left_shift_im hw) k z hz).tsum_add
    (regularized_summable (I*w) (right_shift_im hw) k z hz)

private theorem pair_deriv (k : ℕ) {w z : ℂ} (hw : 0 < w.re) (hz : z ∈ parameterDisk) :
    HasDerivAt (fun y ↦ cosineSeries (pairKernel k w y))
      (cosineSeries (pairKernel (k+1) w z)) z := by
  rw [pair_series (k+1) hw hz]
  apply ((parameter_regularizedSum (-(I*w)) (left_shift_im hw) k z hz).add
    (parameter_regularizedSum (I*w) (right_shift_im hw) k z hz)).congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
  exact pair_series k hw hy

private theorem iterated_pair (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Set.EqOn (iteratedDeriv k (fun z ↦ cosineSeries (powerPair w z)))
      (fun z ↦ cosineSeries (pairKernel k w z)) parameterDisk := by
  induction k with
  | zero => intro z _; simp [iteratedDeriv_zero, pairKernel_zero_order]
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    apply ((pair_deriv k hw hz).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact ih hy

private theorem zero_mem_parameterDisk : (0 : ℂ) ∈ parameterDisk := by
  simp [parameterDisk]

private theorem logPair_limit (k : ℕ) {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, logPair k w t * cw (frequency n) t)
      atTop (𝓝 (((-2 : ℂ)^k)⁻¹ *
        (regularized (-(I*w)) k 0 n + regularized (I*w) k 0 n))) := by
  have h := (pair_limits k hw zero_mem_parameterDisk n).const_mul (((-2 : ℂ)^k)⁻¹)
  apply h.congr
  intro T
  simp_rw [pairKernel_zero_parameter, mul_assoc, intervalIntegral.integral_const_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (-2 : ℂ) ≠ 0)), one_mul]

private theorem logPair_summable (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Summable (fun n ↦ cosineIntegral n (logPair k w)) := by
  have h (n : ℕ) := (logPair_limit k hw n).limUnder_eq
  simp only [cosineIntegral, h]
  exact ((regularized_summable (-(I*w)) (left_shift_im hw) k 0 zero_mem_parameterDisk).add
    (regularized_summable (I*w) (right_shift_im hw) k 0 zero_mem_parameterDisk)).mul_left _

private theorem logPair_series (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    cosineSeries (pairKernel k w 0) = (-2 : ℂ)^k * cosineSeries (logPair k w) := by
  have h (n : ℕ) : cosineIntegral n (pairKernel k w 0) =
      (-2 : ℂ)^k * cosineIntegral n (logPair k w) := by
    simp only [cosineIntegral, (pair_limits k hw zero_mem_parameterDisk n).limUnder_eq,
      (logPair_limit k hw n).limUnder_eq]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (-2 : ℂ) ≠ 0)), one_mul]
  simp only [cosineSeries, h, tsum_mul_left]

private theorem corrected_limit (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (iteratedDeriv k (fun z ↦ cosineSeries (powerPair w z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 ((-2 : ℂ)^k * cosineSeries (logPair k w))) := by
  rw [← logPair_series k hw]
  have h : Tendsto (fun y ↦ cosineSeries (pairKernel k w y))
        (𝓝[≠] (0 : ℂ)) (𝓝 (cosineSeries (pairKernel k w 0))) :=
    (pair_deriv k hw zero_mem_parameterDisk).continuousAt.continuousWithinAt
  apply h.congr'
  filter_upwards [(nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    (Metric.isOpen_ball.mem_nhds zero_mem_parameterDisk)] with z hz
  exact (iterated_pair k hw hz).symm

/-- The two cosine series converge as series of improper integrals. For each natural order,
the complex derivative limit equals the logarithmic cosine series on the right half-plane. -/
theorem corrected (k : ℕ) (w : ℂ) (hw : 0 < w.re) :
    (∀ z : ℂ, ‖z‖ < 1/8 →
      (∀ n : ℕ, Tendsto
        (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, powerPair w z t * cw (frequency n) t)
        atTop (𝓝 (cosineIntegral n (powerPair w z)))) ∧
      Summable (fun n ↦ cosineIntegral n (powerPair w z))) ∧
    (∀ n : ℕ, Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, logPair k w t * cw (frequency n) t)
      atTop (𝓝 (cosineIntegral n (logPair k w)))) ∧
    Summable (fun n ↦ cosineIntegral n (logPair k w)) ∧
    Tendsto (iteratedDeriv k (fun z ↦ cosineSeries (powerPair w z)))
      (𝓝[≠] (0 : ℂ)) (𝓝 ((-2 : ℂ)^k * cosineSeries (logPair k w))) := by
  refine ⟨?_, ?_, logPair_summable k hw, corrected_limit k hw⟩
  · intro z hz
    have hmem : z ∈ parameterDisk := by
      simpa [parameterDisk, Metric.mem_ball, dist_zero_right] using hz
    have hs (n : ℕ) := pair_limits 0 hw hmem n
    simp only [pairKernel_zero_order] at hs
    refine ⟨fun n ↦ ?_, ?_⟩
    · rw [cosineIntegral, (hs n).limUnder_eq]
      exact hs n
    · simpa only [pairKernel_zero_order] using pair_summable 0 hw hmem
  · intro n
    rw [cosineIntegral, (logPair_limit k hw n).limUnder_eq]
    exact logPair_limit k hw n

private theorem printed_correction_one : printedCorrection 1 1 = (Real.pi : ℂ) / 2 := by
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  norm_num [printedCorrection, Complex.log_neg_I, Complex.log_I, zpow_neg, hI]
  field_simp
  rw [Complex.I_sq]
  ring

private theorem discrepancy : printedLeft 1 1 - printedRight 1 1 = -(Real.pi : ℂ) / 2 := by
  rw [printedLeft, (corrected 1 1 (by simp)).2.2.2.limUnder_eq,
    printedRight, printed_correction_one]
  ring

theorem result : ¬ claim := by
  intro h
  have he := h 1 1 zero_lt_one
  push_cast at he
  have hzero := sub_eq_zero.mpr he
  rw [discrepancy] at hzero
  exact (div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (by norm_num)) hzero


end D5.S3.Analytic.Fourier.ChorgeCosineRefutation
