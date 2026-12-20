/- GID: D5/S3/Weil/ZetaExplicit/MontgomeryGammaRemainder
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaExplicit/MontgomeryGammaRemainder
   mirror-E: none(waiver:analytic-explicit-formula)
   anchors: []
   utility: none
   digest: The Montgomery Gamma integral has a uniform centered remainder. -/

import D5.S3.Weil.Mertens.Cryptids.DigammaBinet.Foundation
import D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Batteries.Tactic.OpenPrivate

/-! A uniform remainder from Fourier inversion and a centered digamma estimate. -/

set_option autoImplicit false

namespace D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder

open Complex MeasureTheory Zeta23 MontgomeryFullFormula
open ConjectureMachines.Semantics.Riemann.DigammaBinet
open scoped FourierTransform

open private laplace shiftedTest abs_exp_transform laplace_integrable shiftedTest_transform from
  D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula

noncomputable section

private noncomputable def arg (r : ℝ) : ℂ := 1 / 4 + I * r / 2

private theorem arg_re (r : ℝ) : (arg r).re = 1 / 4 := by
  simp [arg, Complex.mul_re]

private theorem arg_norm_lower (r : ℝ) : 1 / 4 ≤ ‖arg r‖ := by
  simpa only [arg_re] using Complex.re_le_norm (arg r)

private theorem residual (r : ℝ) :
    |(digamma (arg r)).re - Real.log ‖arg r‖| ≤ 4 := by
  have h := norm_digamma_sub_log_le_norm_add_re (s := arg r) (by rw [arg_re]; norm_num)
  have hb : 1 / (2 * ‖arg r‖) ≤ 2 := by
    refine (div_le_iff₀ (by linarith [arg_norm_lower r])).2 ?_
    linarith [arg_norm_lower r]
  rw [arg_re] at h
  have hre := Complex.abs_re_le_norm (digamma (arg r) - log (arg r))
  rw [Complex.sub_re, Complex.log_re] at hre
  linarith

private theorem norm_diff (r t : ℝ) : ‖arg r - arg t‖ = |r - t| / 2 := by
  rw [show arg r - arg t = I * (((r - t : ℝ) : ℂ)) / 2 by unfold arg; push_cast; ring,
    norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num

private theorem log_norm_diff (r t : ℝ) :
    Real.log ‖arg r‖ - Real.log ‖arg t‖ ≤ Real.log (1 + 2 * |r - t|) := by
  have hNr : 0 < ‖arg r‖ := by linarith [arg_norm_lower r]
  have hNt : 0 < ‖arg t‖ := by linarith [arg_norm_lower t]
  rw [← Real.log_div hNr.ne' hNt.ne']
  apply Real.log_le_log (div_pos hNr hNt)
  apply (div_le_iff₀ hNt).2
  have htri := norm_add_le (arg r - arg t) (arg t)
  rw [sub_add_cancel, norm_diff] at htri
  nlinarith [mul_nonneg (abs_nonneg (r-t)) (sub_nonneg.mpr (arg_norm_lower t))]

private theorem centered_increment (r t : ℝ) :
    |Zeta23.EF.gammaBracket r - Zeta23.EF.gammaBracket t| ≤
      8 + Real.log (1 + 2 * |r-t|) := by
  have hn : |Real.log ‖arg r‖ - Real.log ‖arg t‖| ≤ Real.log (1 + 2 * |r-t|) := by
    refine abs_le.mpr ⟨?_, log_norm_diff r t⟩
    have hs := log_norm_diff t r
    rw [abs_sub_comm t r] at hs
    linarith
  change |(digamma (arg r)).re - Real.log Real.pi -
    ((digamma (arg t)).re - Real.log Real.pi)| ≤ _
  have he : (digamma (arg r)).re - Real.log Real.pi -
      ((digamma (arg t)).re - Real.log Real.pi) =
      ((digamma (arg r)).re - Real.log ‖arg r‖) +
        (Real.log ‖arg r‖ - Real.log ‖arg t‖) -
        ((digamma (arg t)).re - Real.log ‖arg t‖) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by
    have ha := (abs_add_le _ _).trans (add_le_add (residual r) hn)
    linarith [residual t])

private theorem cauchy_log_integrable :
    Integrable (fun u : ℝ => 2 * (8 + Real.log (1 + 2 * |u|)) / (1 + u ^ 2)) := by
  have hBracket : Integrable (fun u : ℝ => (1 + u ^ 2) ^ (-3 / 4 : ℝ)) := by
    simpa only [Real.norm_eq_abs, sq_abs, show (-(3/2 : ℝ) / 2) = -3/4 by norm_num]
      using (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3/2)
        (by simp; norm_num))
  have hmeas : Measurable (fun u : ℝ => 2 * (8 + Real.log (1 + 2 * |u|)) / (1 + u ^ 2)) := by
    fun_prop
  refine (hBracket.const_mul 32).mono' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  let a : ℝ := 1 + u^2
  let b : ℝ := 1 + 2*|u|
  have ha : 1 ≤ a := le_add_of_nonneg_right (sq_nonneg u)
  have ha0 : 0 < a := by linarith
  have hb : 1 ≤ b := le_add_of_nonneg_right (mul_nonneg (by norm_num) (abs_nonneg u))
  have hb' : b ≤ 2*a := by
    dsimp [a, b]
    nlinarith [sq_abs u, sq_nonneg (|u| - 1/2)]
  have hpow : (1 : ℝ) ≤ a ^ (1/4 : ℝ) := Real.one_le_rpow ha (by norm_num)
  have hlog : Real.log b ≤ 8 * a ^ (1/4 : ℝ) := by
    have h := Real.log_le_rpow_div (x := b) (ε := (1/4 : ℝ)) (by linarith) (by norm_num)
    have hbpow := Real.rpow_le_rpow (z := (1/4 : ℝ)) (show 0 ≤ b by linarith) hb' (by norm_num)
    rw [Real.mul_rpow (by norm_num) ha0.le] at hbpow
    have h2 : (2 : ℝ) ^ (1/4 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1/4 : ℝ) ≤ 1)
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ha0.le (1/4 : ℝ))
    linarith
  change ‖2 * (8 + Real.log b) / a‖ ≤ 32 * a ^ (-3/4 : ℝ)
  rw [Real.norm_of_nonneg (div_nonneg
    (mul_nonneg (by norm_num) (add_nonneg (by norm_num) (Real.log_nonneg hb))) ha0.le)]
  apply (div_le_iff₀ ha0).2
  have he : a ^ (-3/4 : ℝ) * a = a ^ (1/4 : ℝ) := by
    calc
      _ = a ^ (-3/4 : ℝ) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ha0]; norm_num
  rw [mul_assoc, he]
  linarith

private theorem montgomery_transform (L t r : ℝ) :
    paperFT (shiftedTest laplace L t) (r : ℂ) =
      Complex.exp (I * (((r - t : ℝ) : ℂ)) * L) * (2 / (1 + (((r-t : ℝ) : ℂ))^2)) := by
  rw [shiftedTest_transform]
  exact congrArg _ (abs_exp_transform (r-t))

private theorem exact_transform_norm (L t r : ℝ) :
    ‖paperFT (shiftedTest laplace L t) (r : ℂ)‖ = 2 / (1 + (r-t)^2) := by
  rw [montgomery_transform, norm_mul, Complex.norm_exp]
  have hphase : (I * (((r - t : ℝ) : ℂ)) * (L : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hphase, Real.exp_zero, one_mul]
  have hcast : (2 / (1 + (((r-t : ℝ) : ℂ))^2) : ℂ) =
      ((2 / (1 + (r-t)^2) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The Gamma term in the Montgomery formula after subtracting its local value divided by `x`. -/
def centeredGammaResidual (x t : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * (∫ r : ℝ, paperFT (montgomeryTest x t) r *
    (Zeta23.EF.gammaBracket r : ℂ)) - ((Zeta23.EF.gammaBracket t / x : ℝ) : ℂ)

/-- An absolute upper bound for the norm of the centered Montgomery Gamma term. -/
def gammaRemainderBound : ℝ :=
  (1 / (2 * Real.pi)) * (∫ u : ℝ, 2 * (8 + Real.log (1 + 2 * |u|)) / (1 + u ^ 2))

/-- The centered Gamma residual has an explicit bound uniform in scale and height. -/
theorem centered_gamma_integral_bound (x t : ℝ) (hx : 1 ≤ x) :
    ‖centeredGammaResidual x t‖ ≤ gammaRemainderBound := by
  let M (u : ℝ) := 2 * (8 + Real.log (1 + 2 * |u|)) / (1 + u ^ 2)
  let k := montgomeryTest x t
  have hn (r : ℝ) : ‖paperFT k (r : ℂ)‖ = 2 / (1 + (r-t)^2) :=
    exact_transform_norm (Real.log x) t r
  have hk : Continuous k := by
    unfold k montgomeryTest shiftedTest laplace
    fun_prop
  have hki : Integrable k := by
    refine ((laplace_integrable.comp_sub_right (Real.log x)).mul_bdd (c := 1) (by fun_prop) ?_)
    exact Filter.Eventually.of_forall fun r => by
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hF : Integrable (fun r : ℝ => paperFT k (r : ℂ)) := by
    refine ((integrable_inv_one_add_sq.comp_sub_right t).const_mul 2).mono' ?_ ?_
    · simp only [k, montgomeryTest, montgomery_transform]
      have hm : Measurable (fun r : ℝ =>
          Complex.exp (I * (((r - t : ℝ) : ℂ)) * Real.log x) *
            (2 / (1 + (((r-t : ℝ) : ℂ))^2))) := by fun_prop
      exact hm.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun r => by rw [hn, div_eq_mul_inv]
  have hf : Integrable (𝓕 k) := by
    have hEq (w : ℝ) : 𝓕 k w = paperFT k ((-(2 * Real.pi) * w : ℝ) : ℂ) := by
      rw [Zeta23.EF.paperFT_ofReal_eq_fourier]
      field_simp
    rw [show (𝓕 k) = (fun r : ℝ => paperFT k (r : ℂ)) ∘ (fun w : ℝ => -(2 * Real.pi) * w) from
      funext hEq]
    exact hF.comp_mul_left' (neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_pos.ne'))
  have hzero := Zeta23.EF.paper_inversion hk hki hf 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hzero
  have hkv : k 0 = ((1 / x : ℝ) : ℂ) := by
    simp [k, montgomeryTest, shiftedTest, laplace, abs_of_nonneg (Real.log_nonneg hx),
      Real.exp_neg, Real.exp_log (by linarith : 0 < x), one_div]
  let g := Zeta23.EF.gammaBracket
  have hG : Integrable (fun r : ℝ => paperFT k r * (g r : ℂ)) :=
    (full_montgomery_explicit_formula x t hx).2.2.2.1
  have h := congrArg (fun z : ℂ => z * (g t : ℂ)) hzero
  rw [hkv, mul_assoc, ← integral_mul_const] at h
  have hcenter : ((g t / x : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r * (g t : ℂ) := by
    convert h using 1
    push_cast
    ring
  change ‖(1 / (2 * Real.pi) : ℂ) * (∫ r : ℝ, paperFT k r * (g r : ℂ)) -
    ((g t / x : ℝ) : ℂ)‖ ≤ _
  rw [hcenter, ← mul_sub, ← integral_sub hG (hF.mul_const _), norm_mul]
  have hbound : ‖∫ r : ℝ, paperFT k r * (g r : ℂ) - paperFT k r * (g t : ℂ)‖ ≤
      ∫ u : ℝ, M u := by
    rw [← integral_sub_right_eq_self M t]
    apply norm_integral_le_of_norm_le (cauchy_log_integrable.comp_sub_right t)
    refine Filter.Eventually.of_forall fun r => ?_
    rw [← mul_sub, norm_mul, hn, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (2 / (1 + (r-t)^2)) * (8 + Real.log (1 + 2 * |r-t|)) :=
        mul_le_mul_of_nonneg_left (centered_increment r t) (by positivity)
      _ = _ := by change _ = M (r-t); unfold M; ring
  have hnorm : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_mul, norm_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

end

end D5.S3.Weil.ZetaExplicit.MontgomeryGammaRemainder
