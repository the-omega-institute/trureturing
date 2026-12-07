/- GID: D5/S3/Weil/ZeroData/CenteredLi/Angle
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Angle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cayley coordinates turn paired zero kernels into finite trigonometric polynomials. -/

import D5.S3.Weil.ZeroData.CenteredLi.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter MeasureTheory
open scoped Topology BigOperators

noncomputable section

namespace D5.S3.Weil.ZeroData.CenteredLi

def cayleyDenom (t : ℝ) : ℝ := t ^ 2 + 1 / 4

def theta (t : ℝ) : ℝ := Real.pi - 2 * Real.arctan (2 * t)

theorem cayleyDenom_pos (t : ℝ) : 0 < cayleyDenom t := by
  unfold cayleyDenom
  positivity

theorem theta_eq_arctan_inv {t : ℝ} (ht : 0 < t) :
    theta t = 2 * Real.arctan ((2 * t)⁻¹) := by
  rw [Real.arctan_inv_of_pos (by positivity : 0 < 2 * t)]
  unfold theta
  ring

theorem theta_pos (t : ℝ) : 0 < theta t := by
  have h := Real.arctan_lt_pi_div_two (2 * t)
  dsimp [theta]
  linarith

theorem theta_lt_pi {t : ℝ} (ht : 0 < t) : theta t < Real.pi := by
  have h := Real.arctan_pos.mpr (show 0 < 2 * t by positivity)
  dsimp [theta]
  linarith

theorem theta_le_inv {t : ℝ} (ht : 0 < t) : theta t ≤ 1 / t := by
  rw [theta_eq_arctan_inv ht]
  have h := Real.arctan_le_self (show 0 ≤ (2 * t)⁻¹ by positivity)
  calc
    2 * Real.arctan ((2 * t)⁻¹) ≤ 2 * (2 * t)⁻¹ := by linarith
    _ = 1 / t := by field_simp [ht.ne']

theorem theta_strictAnti : StrictAnti theta := by
  intro x y hxy
  have h := Real.arctan_strictMono (show 2 * x < 2 * y by linarith)
  dsimp [theta]
  linarith

theorem hasDerivAt_theta (t : ℝ) :
    HasDerivAt theta (-1 / cayleyDenom t) t := by
  have h := (hasDerivAt_const t Real.pi).sub
    ((((hasDerivAt_id t).const_mul 2).arctan).const_mul 2)
  convert h using 1
  · rfl
  · dsimp [cayleyDenom]
    field_simp [show t ^ 2 + (1 / 4 : ℝ) ≠ 0 by positivity,
      show 1 + (2 * t) ^ 2 ≠ 0 by positivity]
    ring

private theorem cos_theta (t : ℝ) :
    Real.cos (theta t) = (4 * t ^ 2 - 1) / (4 * t ^ 2 + 1) := by
  simp only [theta, Real.cos_sub, Real.cos_pi, Real.sin_pi, neg_one_mul,
    zero_mul, sub_zero]
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp [show 4 * t ^ 2 + 1 ≠ 0 by positivity,
    show 1 + (2 * t) ^ 2 ≠ 0 by positivity]
  ring

private theorem sin_theta (t : ℝ) :
    Real.sin (theta t) = 4 * t / (4 * t ^ 2 + 1) := by
  simp only [theta, Real.sin_sub, Real.sin_pi, Real.cos_pi, zero_mul,
    neg_one_mul, zero_sub, neg_neg]
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h : 0 < 1 + (2 * t) ^ 2 := by positivity
  have hs : Real.sqrt (1 + (2 * t) ^ 2) ^ 2 = 1 + (2 * t) ^ 2 :=
    Real.sq_sqrt h.le
  have hs0 := (Real.sqrt_pos.2 h).ne'
  field_simp [hs0, show 4 * t ^ 2 + 1 ≠ 0 by positivity]
  simp only [mul_pow] at hs
  norm_num at hs ⊢
  rw [hs] <;> ring

theorem q_re (t : ℝ) : (q t).re = (4 * t ^ 2 - 1) / (4 * t ^ 2 + 1) := by
  simp only [q, a, Complex.sub_re, Complex.one_re, Complex.inv_re,
    Complex.add_re, Complex.div_re, Complex.natCast_re, Complex.natCast_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  norm_num
  field_simp [show 4 * t ^ 2 + 1 ≠ 0 by positivity,
    show t ^ 2 + (1 / 4 : ℝ) ≠ 0 by positivity]
  ring

theorem q_im (t : ℝ) : (q t).im = 4 * t / (4 * t ^ 2 + 1) := by
  simp only [q, a, Complex.sub_im, Complex.one_im, Complex.inv_im,
    Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im,
    Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  norm_num
  field_simp [show 4 * t ^ 2 + 1 ≠ 0 by positivity,
    show t ^ 2 + (1 / 4 : ℝ) ≠ 0 by positivity]
  ring

theorem q_eq_exp_theta (t : ℝ) :
    q t = Complex.exp (Complex.I * (theta t : ℂ)) := by
  apply Complex.ext
  · rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, q_re, cos_theta]
  · rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, q_im, sin_theta]

theorem q_pow_eq_exp_theta (t : ℝ) (n : ℕ) :
    q t ^ n = Complex.exp ((n : ℂ) * (Complex.I * (theta t : ℂ))) := by
  rw [Complex.exp_nat_mul, q_eq_exp_theta]

theorem norm_q (t : ℝ) : ‖q t‖ = 1 := by
  rw [q_eq_exp_theta, Complex.norm_exp_I_mul_ofReal]

theorem a_denominator_ne_zero (t : ℝ) : (1 / 2 : ℂ) + Complex.I * t ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num at h'

theorem hasDerivAt_a (t : ℝ) : HasDerivAt a (-Complex.I * a t ^ 2) t := by
  have h : HasDerivAt (fun u : ℝ => (1 / 2 : ℂ) + Complex.I * (u : ℂ)) Complex.I t := by
    convert (hasDerivAt_const t (1 / 2 : ℂ)).add
      ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I) using 1
    · funext u
      rfl
    · simp
  convert h.inv (a_denominator_ne_zero t) using 1
  · rfl
  · simp only [a, div_eq_mul_inv, inv_pow]

theorem norm_a_sq (t : ℝ) : ‖a t‖ ^ 2 = (cayleyDenom t)⁻¹ := by
  rw [Complex.sq_norm]
  unfold a
  rw [Complex.normSq_inv]
  congr 1
  norm_num [Complex.normSq_apply, cayleyDenom, Complex.mul_re, Complex.mul_im] <;> ring

theorem norm_a (t : ℝ) : ‖a t‖ = (Real.sqrt (cayleyDenom t))⁻¹ := by
  have h := norm_a_sq t
  have hs := Real.sq_sqrt (cayleyDenom_pos t).le
  have hs0 := (Real.sqrt_pos.2 (cayleyDenom_pos t)).ne'
  have ha := norm_nonneg (a t)
  have hsi : 0 ≤ (Real.sqrt (cayleyDenom t))⁻¹ := by positivity
  apply (sq_eq_sq₀ ha hsi).mp
  rw [h, inv_pow, hs]

theorem abs_kernel_le (n : ℕ) (t : ℝ) :
    |kernel n t| ≤ 2 / Real.sqrt (cayleyDenom t) := by
  calc
    |kernel n t| = 2 * |(a t * q t ^ n).re| := by
      simp [kernel, abs_mul]
    _ ≤ 2 * ‖a t * q t ^ n‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ = 2 / Real.sqrt (cayleyDenom t) := by
      rw [norm_mul, norm_pow, norm_q, one_pow, mul_one, norm_a]
      ring

theorem cayleyDenom_mul_a (t : ℝ) :
    (cayleyDenom t : ℂ) * a t = (1 / 2 : ℂ) - Complex.I * t := by
  rw [a, ← div_eq_mul_inv]
  apply (div_eq_iff (a_denominator_ne_zero t)).mpr
  apply Complex.ext <;>
    norm_num [cayleyDenom, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

theorem cayleyDenom_mul_a_sq (t : ℝ) :
    (cayleyDenom t : ℂ) * a t ^ 2 = -q t := by
  have hza : ((1 / 2 : ℂ) + Complex.I * t) * a t = 1 :=
    mul_inv_cancel₀ (a_denominator_ne_zero t)
  calc
    (cayleyDenom t : ℂ) * a t ^ 2 =
        ((cayleyDenom t : ℂ) * a t) * a t := by ring
    _ = ((1 / 2 : ℂ) - Complex.I * t) * a t := by rw [cayleyDenom_mul_a]
    _ = (1 - ((1 / 2 : ℂ) + Complex.I * t)) * a t := by congr 1; ring
    _ = a t - ((1 / 2 : ℂ) + Complex.I * t) * a t := by ring
    _ = a t - 1 := by rw [hza]
    _ = -q t := by unfold q; ring

theorem q_pow_re (t : ℝ) (n : ℕ) :
    (q t ^ n).re = Real.cos ((n : ℝ) * theta t) := by
  rw [q_pow_eq_exp_theta]
  convert Complex.exp_ofReal_mul_I_re ((n : ℝ) * theta t) using 1
  congr 2
  push_cast
  ring

private theorem cayleyDenom_mul_kernel_succ (n : ℕ) (t : ℝ) :
    cayleyDenom t * (kernel (n + 1) t - kernel n t) = 2 * (q t ^ (n + 1)).re := by
  have hc : (cayleyDenom t : ℂ) *
      (a t * q t ^ (n + 1) - a t * q t ^ n) = q t ^ (n + 1) := by
    calc
      _ = -((cayleyDenom t : ℂ) * a t ^ 2) * q t ^ n := by
        rw [pow_succ]
        simp only [q]
        ring
      _ = _ := by rw [cayleyDenom_mul_a_sq, neg_neg, pow_succ]; ring
  have hr := congrArg Complex.re hc
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_re] at hr
  dsimp [kernel]
  simp only [Complex.mul_re]
  nlinarith only [hr]

/-- The paired Cayley kernel becomes the finite Dirichlet polynomial after its Jacobian. -/
theorem cayleyDenom_mul_kernel (n : ℕ) (t : ℝ) :
    cayleyDenom t * kernel n t =
      1 + 2 * ∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * theta t) := by
  induction n with
  | zero =>
      have hr := congrArg Complex.re (cayleyDenom_mul_a t)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.sub_re, Complex.div_re, Complex.one_re, Complex.one_im,
        Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re] at hr
      simp only [kernel, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty,
        mul_zero, add_zero]
      norm_num at hr
      nlinarith
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs := cayleyDenom_mul_kernel_succ n t
      rw [q_pow_re] at hs
      nlinarith

end D5.S3.Weil.ZeroData.CenteredLi
