/- GID: D5/S3/Weil/ZeroData/CenteredLi/Error
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Error
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two explicit amplitudes control the derivative of the paired zero kernel. -/

import D5.S3.Weil.ZeroData.CenteredLi.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter MeasureTheory
open scoped Topology BigOperators
open D5.S3.Analytic.Oscillation.OrdinateCounting

noncomputable section

namespace D5.S3.Weil.ZeroData.CenteredLi

theorem measurable_mainTerm : Measurable mainTerm := by
  unfold mainTerm
  fun_prop

theorem measurable_error (S : Spectrum) : Measurable (error S) :=
  (count_mono S).measurable.sub measurable_mainTerm

def discrepancyAmplitude (S : Spectrum) (t : ℝ) : ℂ :=
  (error S t : ℂ) * (-Complex.I * a t ^ 2)

def phaseAmplitude (S : Spectrum) (t : ℝ) : ℂ :=
  (error S t : ℂ) * (Complex.I * (-1 / cayleyDenom t : ℝ) * a t)

theorem measurable_discrepancyAmplitude (S : Spectrum) :
    Measurable (discrepancyAmplitude S) := by
  have ha : Measurable a := (continuous_iff_continuousAt.mpr
    (fun t => (hasDerivAt_a t).continuousAt)).measurable
  exact (Complex.continuous_ofReal.measurable.comp (measurable_error S)).mul
    (measurable_const.mul (ha.pow_const 2))

theorem measurable_phaseAmplitude (S : Spectrum) :
    Measurable (phaseAmplitude S) := by
  have ha : Measurable a := (continuous_iff_continuousAt.mpr
    (fun t => (hasDerivAt_a t).continuousAt)).measurable
  have hd : Measurable cayleyDenom := by unfold cayleyDenom; fun_prop
  exact (Complex.continuous_ofReal.measurable.comp (measurable_error S)).mul
    ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_const.div hd))).mul ha)

theorem discrepancyAmplitude_weighted_sq (S : Spectrum) (t : ℝ) :
    cayleyDenom t * ‖discrepancyAmplitude S t‖ ^ 2 =
      error S t ^ 2 / cayleyDenom t := by
  simp only [discrepancyAmplitude, norm_mul, norm_neg, Complex.norm_I,
    norm_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, norm_a_sq]
  field_simp [(cayleyDenom_pos t).ne']

theorem phaseAmplitude_weighted_sq (S : Spectrum) (t : ℝ) :
    cayleyDenom t * ‖phaseAmplitude S t‖ ^ 2 =
      error S t ^ 2 / cayleyDenom t ^ 2 := by
  simp only [phaseAmplitude, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    neg_one_sq, norm_a_sq]
  field_simp [(cayleyDenom_pos t).ne']

theorem norm_discrepancyAmplitude (S : Spectrum) (t : ℝ) :
    ‖discrepancyAmplitude S t‖ = |error S t| / cayleyDenom t := by
  simp only [discrepancyAmplitude, norm_mul, norm_neg, Complex.norm_I,
    norm_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_a_sq, div_eq_mul_inv]

theorem norm_phaseAmplitude (S : Spectrum) (t : ℝ) :
    ‖phaseAmplitude S t‖ = |error S t| /
      (cayleyDenom t * Real.sqrt (cayleyDenom t)) := by
  simp only [phaseAmplitude, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_neg, abs_one,
    abs_of_pos (cayleyDenom_pos t), norm_a, div_eq_mul_inv, mul_inv_rev, abs_inv]
  ring

theorem kernel_fourier_derivative (n : ℕ) (t : ℝ) :
    deriv (kernel n) t =
      2 * ((-Complex.I * a t ^ 2) * q t ^ n +
        (n : ℂ) * (Complex.I * (-1 / cayleyDenom t : ℝ) * a t) * q t ^ n).re := by
  have hphase := (((hasDerivAt_theta t).ofReal_comp.const_mul Complex.I).const_mul
    (n : ℂ)).cexp
  have heq : (fun u : ℝ => Complex.exp ((n : ℂ) * (Complex.I * (theta u : ℂ)))) =
      (fun u => q u ^ n) := by
    funext u
    exact (q_pow_eq_exp_theta u n).symm
  rw [heq] at hphase
  have hd := (hasDerivAt_a t).mul hphase
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).const_mul 2
  simp only [Complex.reCLM_apply] at hr
  convert hr.deriv using 1
  · rfl
  · congr 2
    rw [← q_pow_eq_exp_theta]
    push_cast
    ring

theorem error_mul_kernel_fourier_derivative (S : Spectrum) (n : ℕ) (t : ℝ) :
    error S t * deriv (kernel n) t =
      2 * (discrepancyAmplitude S t * q t ^ n).re +
        2 * (n : ℝ) * (phaseAmplitude S t * q t ^ n).re := by
  rw [kernel_fourier_derivative]
  simp [discrepancyAmplitude, phaseAmplitude, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  <;> ring

/-- The height-space error term splits into the two actual Fourier amplitudes. -/
theorem remainder_eq_two_integrals (S : Spectrum) {U : ℝ} (n : ℕ)
    (hF : IntegrableOn (fun t => discrepancyAmplitude S t * q t ^ n) (Ioi U))
    (hG : IntegrableOn (fun t => phaseAmplitude S t * q t ^ n) (Ioi U)) :
    remainder S U n = -error S U * kernel n U -
      2 * (∫ t in Ioi U, discrepancyAmplitude S t * q t ^ n).re -
      2 * (n : ℝ) * (∫ t in Ioi U, phaseAmplitude S t * q t ^ n).re := by
  unfold remainder
  simp_rw [error_mul_kernel_fourier_derivative]
  have hFreal : IntegrableOn (fun t => (discrepancyAmplitude S t * q t ^ n).re)
      (Ioi U) := by exact hF.re
  have hGreal : IntegrableOn (fun t => (phaseAmplitude S t * q t ^ n).re)
      (Ioi U) := by exact hG.re
  have hFint : (∫ t in Ioi U, (discrepancyAmplitude S t * q t ^ n).re) =
      (∫ t in Ioi U, discrepancyAmplitude S t * q t ^ n).re := integral_re hF
  have hGint : (∫ t in Ioi U, (phaseAmplitude S t * q t ^ n).re) =
      (∫ t in Ioi U, phaseAmplitude S t * q t ^ n).re := integral_re hG
  rw [integral_add (hFreal.const_mul 2) (hGreal.const_mul (2 * (n : ℝ))),
    integral_const_mul, integral_const_mul, hFint, hGint]
  ring

theorem logarithmic_error_eventually_power_bound (S : Spectrum) {D : ℝ}
    (hD : 0 ≤ D)
    (hE : ∀ᶠ t : ℝ in atTop, |error S t| ≤ D * Real.log (t + 2) ^ 2) :
    ∀ᶠ t : ℝ in atTop, |error S t| ≤ (4 * D) * t ^ (1 / 8 : ℝ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (show 0 < (1 / 8 : ℝ) by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hE, hsmall, eventually_ge_atTop (2 : ℝ)] with t ht hs ht2
  have ht0 : 0 < t := by linarith
  have hl : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
  have hlog : Real.log (t + 2) ≤ 2 * Real.log t := by
    calc
      Real.log (t + 2) ≤ Real.log (t ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have hs' : Real.log t ^ 2 ≤ t ^ (1 / 8 : ℝ) := by
    simpa only [Real.rpow_two, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (Real.log t)),
      abs_of_nonneg (Real.rpow_nonneg ht0.le _)] using hs
  calc
    |error S t| ≤ D * Real.log (t + 2) ^ 2 := ht
    _ ≤ D * (2 * Real.log t) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl2 hlog 2) hD
    _ ≤ (4 * D) * t ^ (1 / 8 : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hs' hD]

private theorem error_square_power_bound (S : Spectrum) {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 < t)
    (hE : |error S t| ≤ C * t ^ (1 / 8 : ℝ)) :
    error S t ^ 2 ≤ C ^ 2 * t ^ (1 / 4 : ℝ) := by
  have hp : (t ^ (1 / 8 : ℝ)) ^ 2 = t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have h := (sq_le_sq₀ (abs_nonneg (error S t))
    (mul_nonneg hC (Real.rpow_nonneg ht.le _))).mpr hE
  simpa only [sq_abs, mul_pow, hp] using h

theorem discrepancy_weight_power_bound (S : Spectrum) {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 < t)
    (hE : |error S t| ≤ C * t ^ (1 / 8 : ℝ)) :
    error S t ^ 2 / cayleyDenom t ≤ C ^ 2 * t ^ (-7 / 4 : ℝ) := by
  have hd : t ^ 2 ≤ cayleyDenom t := by dsimp [cayleyDenom]; linarith
  calc
    error S t ^ 2 / cayleyDenom t ≤ error S t ^ 2 / t ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ht) hd
    _ ≤ (C ^ 2 * t ^ (1 / 4 : ℝ)) / t ^ 2 :=
      div_le_div_of_nonneg_right (error_square_power_bound S hC ht hE) (sq_nonneg _)
    _ = C ^ 2 * t ^ (-7 / 4 : ℝ) := by
      rw [mul_div_assoc, ← Real.rpow_sub_natCast ht.ne']
      norm_num

theorem phase_weight_power_bound (S : Spectrum) {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 < t)
    (hE : |error S t| ≤ C * t ^ (1 / 8 : ℝ)) :
    error S t ^ 2 / cayleyDenom t ^ 2 ≤ C ^ 2 * t ^ (-15 / 4 : ℝ) := by
  have hd : t ^ 4 ≤ cayleyDenom t ^ 2 := by
    have h : t ^ 2 ≤ cayleyDenom t := by dsimp [cayleyDenom]; linarith
    have hh := pow_le_pow_left₀ (sq_nonneg t) h 2
    simpa only [← pow_mul] using hh
  calc
    error S t ^ 2 / cayleyDenom t ^ 2 ≤ error S t ^ 2 / t ^ 4 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos ht 4) hd
    _ ≤ (C ^ 2 * t ^ (1 / 4 : ℝ)) / t ^ 4 :=
      div_le_div_of_nonneg_right (error_square_power_bound S hC ht hE) (by positivity)
    _ = C ^ 2 * t ^ (-15 / 4 : ℝ) := by
      rw [mul_div_assoc, ← Real.rpow_sub_natCast ht.ne']
      norm_num

theorem discrepancy_weight_integrable (S : Spectrum) {C U : ℝ}
    (hC : 0 ≤ C) (hU : 0 < U)
    (hE : ∀ t ∈ Ioi U, |error S t| ≤ C * t ^ (1 / 8 : ℝ)) :
    IntegrableOn (fun t => error S t ^ 2 / cayleyDenom t) (Ioi U) := by
  have hm : Measurable (fun t => error S t ^ 2 / cayleyDenom t) := by
    exact ((measurable_error S).pow_const 2).div (by unfold cayleyDenom; fun_prop)
  apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-7 / 4 : ℝ) < -1) hU).const_mul
    (C ^ 2)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (cayleyDenom_pos t).le)]
  exact discrepancy_weight_power_bound S hC (hU.trans ht) (hE t ht)

theorem phase_weight_integrable (S : Spectrum) {C U : ℝ}
    (hC : 0 ≤ C) (hU : 0 < U)
    (hE : ∀ t ∈ Ioi U, |error S t| ≤ C * t ^ (1 / 8 : ℝ)) :
    IntegrableOn (fun t => error S t ^ 2 / cayleyDenom t ^ 2) (Ioi U) := by
  have hm : Measurable (fun t => error S t ^ 2 / cayleyDenom t ^ 2) := by
    exact ((measurable_error S).pow_const 2).div (by unfold cayleyDenom; fun_prop)
  apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-15 / 4 : ℝ) < -1) hU).const_mul
    (C ^ 2)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact phase_weight_power_bound S hC (hU.trans ht) (hE t ht)

theorem discrepancy_weight_integral_bound (S : Spectrum) {C U : ℝ}
    (hC : 0 ≤ C) (hU : 0 < U)
    (hE : ∀ t ∈ Ioi U, |error S t| ≤ C * t ^ (1 / 8 : ℝ)) :
    (∫ t in Ioi U, error S t ^ 2 / cayleyDenom t) ≤
      (4 * C ^ 2 / 3) * U ^ (-3 / 4 : ℝ) := by
  calc
    _ ≤ ∫ t in Ioi U, C ^ 2 * t ^ (-7 / 4 : ℝ) := by
      apply integral_mono_ae (discrepancy_weight_integrable S hC hU hE)
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-7 / 4 : ℝ) < -1) hU).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact discrepancy_weight_power_bound S hC (hU.trans ht) (hE t ht)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt
        (by norm_num : (-7 / 4 : ℝ) < -1) hU]
      norm_num
      ring

theorem phase_weight_integral_bound (S : Spectrum) {C U : ℝ}
    (hC : 0 ≤ C) (hU : 0 < U)
    (hE : ∀ t ∈ Ioi U, |error S t| ≤ C * t ^ (1 / 8 : ℝ)) :
    (∫ t in Ioi U, error S t ^ 2 / cayleyDenom t ^ 2) ≤
      (4 * C ^ 2 / 11) * U ^ (-11 / 4 : ℝ) := by
  calc
    _ ≤ ∫ t in Ioi U, C ^ 2 * t ^ (-15 / 4 : ℝ) := by
      apply integral_mono_ae (phase_weight_integrable S hC hU hE)
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-15 / 4 : ℝ) < -1) hU).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact phase_weight_power_bound S hC (hU.trans ht) (hE t ht)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt
        (by norm_num : (-15 / 4 : ℝ) < -1) hU]
      norm_num
      ring

theorem discrepancy_amplitude_integrable (S : Spectrum) {C U : ℝ}
    (hC : 0 ≤ C) (hU : 0 < U)
    (hE : ∀ t ∈ Ioi U, |error S t| ≤ C * t ^ (1 / 8 : ℝ)) (n : ℕ) :
    IntegrableOn (fun t => discrepancyAmplitude S t * q t ^ n) (Ioi U) := by
  have hq : Measurable q := by
    unfold q
    exact measurable_const.sub (continuous_iff_continuousAt.mpr
      (fun t => (hasDerivAt_a t).continuousAt)).measurable
  have hm := (measurable_discrepancyAmplitude S).mul (hq.pow_const n)
  apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-15 / 8 : ℝ) < -1) hU).const_mul
    C).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hU.trans ht
  dsimp only [Pi.mul_apply]
  rw [norm_mul, norm_pow, norm_q, one_pow, mul_one, norm_discrepancyAmplitude]
  calc
    |error S t| / cayleyDenom t ≤ |error S t| / t ^ 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos ht0)
        (by dsimp [cayleyDenom]; linarith)
    _ ≤ (C * t ^ (1 / 8 : ℝ)) / t ^ 2 :=
      div_le_div_of_nonneg_right (hE t ht) (sq_nonneg _)
    _ = C * t ^ (-15 / 8 : ℝ) := by
      rw [mul_div_assoc, ← Real.rpow_sub_natCast ht0.ne']
      norm_num

theorem phase_amplitude_integrable (S : Spectrum) {C U : ℝ}
    (hC : 0 ≤ C) (hU : 0 < U)
    (hE : ∀ t ∈ Ioi U, |error S t| ≤ C * t ^ (1 / 8 : ℝ)) (n : ℕ) :
    IntegrableOn (fun t => phaseAmplitude S t * q t ^ n) (Ioi U) := by
  have hq : Measurable q := by
    unfold q
    exact measurable_const.sub (continuous_iff_continuousAt.mpr
      (fun t => (hasDerivAt_a t).continuousAt)).measurable
  have hm := (measurable_phaseAmplitude S).mul (hq.pow_const n)
  apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-23 / 8 : ℝ) < -1) hU).const_mul
    C).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hU.trans ht
  have htd : t ^ 2 ≤ cayleyDenom t := by dsimp [cayleyDenom]; linarith
  have hts : t ≤ Real.sqrt (cayleyDenom t) := by
    nlinarith [Real.sq_sqrt (cayleyDenom_pos t).le, Real.sqrt_nonneg (cayleyDenom t)]
  have hden : t ^ 3 ≤ cayleyDenom t * Real.sqrt (cayleyDenom t) := by
    calc
      t ^ 3 = t ^ 2 * t := by ring
      _ ≤ cayleyDenom t * Real.sqrt (cayleyDenom t) :=
        mul_le_mul htd hts ht0.le (cayleyDenom_pos t).le
  dsimp only [Pi.mul_apply]
  rw [norm_mul, norm_pow, norm_q, one_pow, mul_one, norm_phaseAmplitude]
  calc
    |error S t| / (cayleyDenom t * Real.sqrt (cayleyDenom t)) ≤
        |error S t| / t ^ 3 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos ht0 3) hden
    _ ≤ (C * t ^ (1 / 8 : ℝ)) / t ^ 3 :=
      div_le_div_of_nonneg_right (hE t ht) (by positivity)
    _ = C * t ^ (-23 / 8 : ℝ) := by
      rw [mul_div_assoc, ← Real.rpow_sub_natCast ht0.ne']
      norm_num

end D5.S3.Weil.ZeroData.CenteredLi
