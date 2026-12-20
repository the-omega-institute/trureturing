/- GID: D5/S3/Weil/ZetaExplicit/MontgomeryPoleReflection
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaExplicit/MontgomeryPoleReflection
   mirror-E: none(waiver:analytic-explicit-formula)
   anchors: []
   utility: none
   digest: The Montgomery poles and reflected prime series admit attained uniform bounds. -/

import D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula
import D5.S3.Weil.ZetaExplicit.ExponentialStripSampling
import Batteries.Tactic.OpenPrivate

/-! Fourier strip and Dirichlet series estimates for the Montgomery formula. -/

set_option autoImplicit false

namespace D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection

noncomputable section

open Real Complex Set MeasureTheory
open D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula

open private laplace shiftedTest from D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula

open private tilted_exp_fourier damping from D5.S3.Weil.ZetaExplicit.ExponentialStripSampling

private theorem laplace_transform_strip (w : ℂ) (hw : |w.im| ≤ 1 / 2) :
    Zeta23.paperFT (fun v => (laplace v : ℂ)) w = 2 / (1 + w ^ 2) := by
  have hwc : (w.re : ℂ) + I * (w.im : ℂ) = w := by
    simpa only [mul_comm I] using Complex.re_add_im w
  have h := (tilted_exp_fourier (a := 1) (beta := w.im) (by norm_num) hw w.re).2
  rw [hwc] at h
  have he (v : ℝ) : (laplace v : ℂ) * Complex.exp (I * w * v) =
      damping 1 w.im v * Complex.exp (I * (w.re : ℂ) * v) := by
    simp only [laplace, damping, Complex.ofReal_exp, ← Complex.exp_add, neg_one_mul]
    congr 1
    have hphase : I * w * (v : ℂ) = I * ((w.re : ℂ) + I * (w.im : ℂ)) * (v : ℂ) :=
      congrArg (fun z : ℂ => I * z * (v : ℂ)) hwc.symm
    rw [hphase]
    push_cast
    linear_combination (w.im : ℂ) * (v : ℂ) * Complex.I_sq
  unfold Zeta23.paperFT at h ⊢
  simp_rw [he]
  simpa using h

private theorem montgomery_transform_strip (x t : ℝ) (z : ℂ) (hz : |z.im| ≤ 1 / 2) :
    Zeta23.paperFT (montgomeryTest x t) z =
      Complex.exp (I * (z - t) * (Real.log x : ℂ)) * (2 / (1 + (z - t) ^ 2)) := by
  let L := Real.log x
  unfold Zeta23.paperFT
  rw [← integral_add_right_eq_self
    (fun u : ℝ => montgomeryTest x t u * Complex.exp (I * z * u)) L]
  change (∫ v : ℝ, shiftedTest laplace L t (v + L) *
      Complex.exp (I * z * ((v + L : ℝ) : ℂ))) = _
  have he (v : ℝ) :
      shiftedTest laplace L t (v + L) * Complex.exp (I * z * ((v + L : ℝ) : ℂ)) =
      Complex.exp (I * (z - t) * (L : ℂ)) *
        ((laplace v : ℂ) * Complex.exp (I * (z - t) * v)) := by
    simp only [shiftedTest, add_sub_cancel_right]
    rw [mul_assoc, ← Complex.exp_add]
    rw [show -I * (t : ℂ) * ((v + L : ℝ) : ℂ) + I * z * ((v + L : ℝ) : ℂ) =
         I * (z - t) * L + I * (z - t) * v by push_cast; ring,
         Complex.exp_add]
    ring
  simp_rw [he]
  rw [Zeta23.EF.cintegral_const_mul]
  exact congrArg (fun c : ℂ => Complex.exp (I * (z - t) * L) * c)
    (laplace_transform_strip (z - t) (by simpa using hz))

private theorem pole_exact (x t : ℝ) (s : ℝ) (hs : |s| ≤ 1 / 2) :
    Zeta23.paperFT (montgomeryTest x t) (I * (s : ℂ)) =
      (Real.exp (-s * Real.log x) : ℂ) *
        Complex.exp (-I * (t : ℂ) * (Real.log x : ℂ)) *
        (2 / ((1 + t ^ 2 - s ^ 2 : ℝ) - I * (2 * s * t : ℝ))) := by
  rw [montgomery_transform_strip x t _ (by simpa [Complex.mul_im] using hs)]
  rw [show I * (I * (s : ℂ) - t) * (Real.log x : ℂ) =
      ((-s * Real.log x : ℝ) : ℂ) + -I * (t : ℂ) * (Real.log x : ℂ) by
    push_cast
    linear_combination (s : ℂ) * (Real.log x : ℂ) * Complex.I_sq]
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  congr 2
  push_cast
  linear_combination (s : ℂ) ^ 2 * Complex.I_sq

private theorem pole_norm_bound (x t s : ℝ) (hs : |s| = 1 / 2) :
    ‖Zeta23.paperFT (montgomeryTest x t) (I * (s : ℂ))‖ ≤
      8 * Real.exp (-s * Real.log x) / (3 * (1 + t ^ 2)) := by
  rw [pole_exact x t s hs.le, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
  have hphase : (-I * (t : ℂ) * (Real.log x : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hphase, Real.exp_zero, mul_one, norm_div, Complex.norm_ofNat]
  have hsq : s ^ 2 = 1 / 4 := by
    rw [← sq_abs, hs]
    norm_num
  let d : ℂ := (1 + t ^ 2 - s ^ 2 : ℝ) - I * (2 * s * t : ℝ)
  change Real.exp (-s * Real.log x) * (2 / ‖d‖) ≤ _
  have hre : d.re = t ^ 2 + 3 / 4 := by
    simp only [d, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, hsq]
    ring
  have hd : (3 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖d‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [hre]
    nlinarith [sq_nonneg t]
  have hd0 : 0 < (3 / 4 : ℝ) * (1 + t ^ 2) := by positivity
  calc
    _ ≤ Real.exp (-s * Real.log x) * (2 / ((3 / 4 : ℝ) * (1 + t ^ 2))) := by
      gcongr
    _ = _ := by
      field_simp [show 1 + t ^ 2 ≠ 0 by positivity]
      ring

private theorem pole_sum_bound (x t : ℝ) :
    ‖Zeta23.paperFT (montgomeryTest x t) (I / 2) +
      Zeta23.paperFT (montgomeryTest x t) (-I / 2)‖ ≤
      8 * (Real.exp (-Real.log x / 2) + Real.exp (Real.log x / 2)) /
        (3 * (1 + t ^ 2)) := by
  have hp := pole_norm_bound x t (1/2) (by norm_num)
  have hm := pole_norm_bound x t (-1/2) (by norm_num)
  rw [show I * ((1 / 2 : ℝ) : ℂ) = I / 2 by push_cast; ring] at hp
  rw [show I * ((-1 / 2 : ℝ) : ℂ) = -I / 2 by push_cast; ring] at hm
  rw [show -(1/2 : ℝ) * Real.log x = -Real.log x / 2 by ring] at hp
  rw [show -(-1/2 : ℝ) * Real.log x = Real.log x / 2 by ring] at hm
  refine (norm_add_le _ _).trans ((add_le_add hp hm).trans_eq ?_)
  ring

private theorem pole_sum_at_zero (x : ℝ) :
    ‖Zeta23.paperFT (montgomeryTest x 0) (I / 2) +
      Zeta23.paperFT (montgomeryTest x 0) (-I / 2)‖ =
      8 * (Real.exp (-Real.log x / 2) + Real.exp (Real.log x / 2)) / 3 := by
  have hp := pole_exact x 0 (1/2) (by norm_num)
  have hm := pole_exact x 0 (-1/2) (by norm_num)
  rw [show I * ((1 / 2 : ℝ) : ℂ) = I / 2 by push_cast; ring] at hp
  rw [show I * ((-1 / 2 : ℝ) : ℂ) = -I / 2 by push_cast; ring] at hm
  rw [show -(1/2 : ℝ) * Real.log x = -Real.log x / 2 by ring] at hp
  rw [show -(-1/2 : ℝ) * Real.log x = Real.log x / 2 by ring] at hm
  rw [hp, hm]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have hden : ((1 + (0 : ℝ) ^ 2 - (1 / 2) ^ 2 : ℝ) : ℂ) = 3 / 4 := by norm_num
  have hdenNeg : ((1 + (0 : ℝ) ^ 2 - (-1 / 2) ^ 2 : ℝ) : ℂ) = 3 / 4 := by norm_num
  rw [sub_zero, sub_zero, hden, hdenNeg]
  have hc : 2 / (3 / 4 : ℂ) = ((8 / 3 : ℝ) : ℂ) := by norm_num
  rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

private theorem pole_sqrt_pair (x : ℝ) (hx : 0 < x) :
    Real.exp (-Real.log x / 2) + Real.exp (Real.log x / 2) =
      Real.sqrt x + 1 / Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  rw [show Real.log x * (1 / 2 : ℝ) = Real.log x / 2 by ring]
  rw [show -Real.log x / 2 = -(Real.log x / 2) by ring, Real.exp_neg, one_div, add_comm]

/-- The Montgomery pole pair obeys the stated envelope, with equality at zero height. -/
theorem pole_pair_bound (x t : ℝ) (hx : 1 ≤ x) :
    ‖Zeta23.paperFT (montgomeryTest x t) (I / 2) +
      Zeta23.paperFT (montgomeryTest x t) (-I / 2)‖ ≤
      8 * (Real.sqrt x + 1 / Real.sqrt x) / (3 * (1 + t ^ 2)) ∧
    ‖Zeta23.paperFT (montgomeryTest x 0) (I / 2) +
      Zeta23.paperFT (montgomeryTest x 0) (-I / 2)‖ =
      8 * (Real.sqrt x + 1 / Real.sqrt x) / 3 := by
  have hs := pole_sqrt_pair x (zero_lt_one.trans_le hx)
  exact ⟨hs ▸ pole_sum_bound x t, hs ▸ pole_sum_at_zero x⟩

open private primeWeight from D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula

private theorem reflected_norm (x t : ℝ) (hx : 0 < x) (n : ℕ) :
    ‖negativePrimeTerm x t n‖ = (ArithmeticFunction.vonMangoldt n /
      ((n : ℝ) * Real.sqrt n)) / x := by
  rw [negativePrimeTerm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by
      unfold primeWeight
      exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.sqrt_nonneg _)) (mul_nonneg hx.le (Nat.cast_nonneg _))),
    Complex.norm_exp]
  have hphase : (I * (t : ℂ) * (Real.log n : ℂ)).re = 0 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul, sub_zero]
  rw [hphase, Real.exp_zero, mul_one, primeWeight, div_div, div_div]
  congr 1
  ring

private theorem reflected_mass_log_derivative :
    ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.sqrt n) : ℝ) : ℂ) =
      -deriv riemannZeta (3 / 2) / riemannZeta (3 / 2) := by
  let s : ℂ := ((3 / 2 : ℝ) : ℂ)
  have hs : 1 < s.re := by norm_num [s]
  have hterm (n : ℕ) :
      LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) s n =
        ((ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.sqrt n) : ℝ) : ℂ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term_zero]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hp : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add hn0, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [LSeries.term_of_ne_zero hn.ne', Complex.ofReal_div, ← hp,
        Complex.ofReal_cpow hn0.le, Complex.ofReal_natCast]
  rw [Complex.ofReal_tsum, tsum_congr (fun n => (hterm n).symm)]
  change LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s = _
  simpa [s] using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

/-- The reflected prime series has a uniform bound attained at zero height. -/
theorem reflected_prime_bound (x t : ℝ) (hx : 1 ≤ x) :
    ‖∑' n, negativePrimeTerm x t n‖ ≤
      (-deriv riemannZeta (3 / 2) / riemannZeta (3 / 2)).re / x ∧
    ‖∑' n, negativePrimeTerm x 0 n‖ =
      (-deriv riemannZeta (3 / 2) / riemannZeta (3 / 2)).re / x := by
  rw [← reflected_mass_log_derivative, Complex.ofReal_re]
  have hx0 := zero_lt_one.trans_le hx
  have hs := (full_montgomery_explicit_formula x t hx).2.2.1
  have hb : (∑' n, ‖negativePrimeTerm x t n‖) =
      (∑' n, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.sqrt n)) / x := by
    simp_rw [reflected_norm x t hx0]
    exact tsum_div_const
  refine ⟨(norm_tsum_le_tsum_norm hs).trans_eq hb, ?_⟩
  have he (n : ℕ) : negativePrimeTerm x 0 n =
      ((ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.sqrt n) / x : ℝ) : ℂ) := by
    simp only [negativePrimeTerm, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, primeWeight, div_div]
    congr 2
    ring
  simp_rw [he]
  rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg, tsum_div_const]
  exact tsum_nonneg fun n => div_nonneg
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))) hx0.le

end

end D5.S3.Weil.ZetaExplicit.MontgomeryPoleReflection
