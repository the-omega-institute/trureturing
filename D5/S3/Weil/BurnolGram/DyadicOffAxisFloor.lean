/- GID: D5/S3/Weil/BurnolGram/DyadicOffAxisFloor
   generality: I
   mirror-B: D5/B/S3/Weil/BurnolGram/DyadicOffAxisFloor
   mirror-E: none(waiver:analytic-transform-estimate)
   anchors: []
   utility: none
   digest: A real-coordinate dyadic tail gives a quantitative pole-multiplied transform floor. -/

import D5.S3.Fourier.DyadicConvolutionDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The native dyadic density has half-widths `R / 2^(n+1)`.
The tail cutoff depends only on the real coordinate of the frequency.
No Riemann hypothesis, spectral positivity, or test-function realization is assumed. -/

set_option autoImplicit false
noncomputable section

namespace D5.S3.Weil.BurnolGram.DyadicOffAxisFloor

open Filter MeasureTheory Set Topology
open D5.S3.Fourier.InfiniteSincProduct
open D5.S3.Fourier.DyadicConvolutionDensity

private theorem sine_norm_square (w : ℂ) :
    ‖Complex.sin w‖ ^ 2 = Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have he : Complex.sin w =
      (Real.sin w.re * Real.cosh w.im : ℝ) +
        (Real.cos w.re * Real.sinh w.im : ℝ) * Complex.I := by
    rw [Complex.sin_eq]
    simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, Complex.ofReal_mul]
  rw [he, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
    sub_zero, zero_sub]
  calc
    _ = Real.sin w.re ^ 2 * Real.cosh w.im ^ 2 +
        Real.cos w.re ^ 2 * Real.sinh w.im ^ 2 := by ring
    _ = Real.sin w.re ^ 2 +
        (Real.sin w.re ^ 2 + Real.cos w.re ^ 2) * Real.sinh w.im ^ 2 := by
      rw [Real.cosh_sq']
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

private theorem im_square_le_sinh_square (y : ℝ) : y ^ 2 ≤ Real.sinh y ^ 2 := by
  have h : |y| ≤ |Real.sinh y| := by
    simpa only [Real.abs_sinh] using
      (Real.self_le_sinh_iff.mpr (abs_nonneg y))
  simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg y) (abs_nonneg (Real.sinh y))).mpr h

private theorem sinc_real_comparison (w : ℂ) :
    |Real.sinc w.re| ≤ ‖complexSinc w‖ := by
  by_cases hw : w = 0
  · simp [hw]
  have hs := Real.abs_sinc_le_one w.re
  have hm : Real.sinc w.re * w.re = Real.sin w.re := by
    by_cases hx : w.re = 0
    · simp [hx]
    · rw [Real.sinc_of_ne_zero hx]
      field_simp
  have hsq : (|Real.sinc w.re| * ‖w‖) ^ 2 ≤ ‖Complex.sin w‖ ^ 2 := by
    rw [mul_pow, sq_abs, Complex.sq_norm, Complex.normSq_apply, sine_norm_square]
    have hs2 : Real.sinc w.re ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using
        (sq_le_sq₀ (abs_nonneg (Real.sinc w.re)) zero_le_one).mpr hs
    have hm2 := congrArg (fun t : ℝ => t ^ 2) hm
    have hy := im_square_le_sinh_square w.im
    nlinarith [mul_nonneg (sub_nonneg.mpr hs2) (sq_nonneg w.im)]
  rw [complexSinc_of_ne_zero hw, norm_div]
  apply (le_div_iff₀ (norm_pos_iff.mpr hw)).mpr
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

private theorem sinc_im_comparison (w : ℂ) :
    |w.im| / ‖w‖ ≤ ‖complexSinc w‖ := by
  by_cases hw : w = 0
  · simp [hw]
  rw [complexSinc_of_ne_zero hw, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, sine_norm_square]
  nlinarith [im_square_le_sinh_square w.im, sq_nonneg (Real.sin w.re)]

private theorem sinc_scaled_im_comparison (a : ℝ) (ha : 0 < a) (z : ℂ) :
    |z.im| / ‖z‖ ≤ ‖complexSinc ((a : ℂ) * z)‖ := by
  have h := sinc_im_comparison ((a : ℂ) * z)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, abs_mul, abs_of_pos ha, norm_mul, Complex.norm_of_nonneg ha.le] at h
  simpa only [mul_div_mul_left _ _ ha.ne'] using h

private theorem real_sinc_lower (x : ℝ) : 1 - x ^ 2 / 6 ≤ Real.sinc x := by
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : 1 - t ^ 2 / 6 ≤ Real.sinc t := by
    by_cases ht0 : t = 0
    · simp [ht0]
    rw [Real.sinc_of_ne_zero ht0]
    apply (le_div_iff₀ (lt_of_le_of_ne ht (Ne.symm ht0))).mpr
    nlinarith [Real.sin_ge_sub_cube ht]
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · simpa only [Real.sinc_neg, neg_sq] using hnonneg (-x) (neg_nonneg.mpr hx)

private theorem four_power (n : ℕ) : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
  rw [sq, ← mul_pow]
  norm_num

private theorem density_floor (R : ℝ) (hR : 0 < R) (z : ℂ) (J : ℕ)
    (hcut : R * |z.re| ≤ (2 : ℝ) ^ J) :
    (1 - (R * z.re) ^ 2 / (18 * (4 : ℝ) ^ J)) * (|z.im| / ‖z‖) ^ J ≤
      ‖densityFourierLaplace (dyadicConvolutionDensity (2 * R)) z‖ := by
  let E : ℝ := (R * z.re) ^ 2 / (18 * (4 : ℝ) ^ J)
  let d : ℕ → ℝ := fun k => E * (3 / 4) * ((1 / 4 : ℝ) ^ k)
  let f : ℕ → ℂ := fun k => complexSinc ((dyadicHalfWidth (2 * R) k : ℝ) * z)
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hE : E ≤ 1 / 18 := by
    have hs : (R * z.re) ^ 2 ≤ (4 : ℝ) ^ J := by
      calc
        _ = (R * |z.re|) ^ 2 := by simp only [mul_pow, sq_abs]
        _ ≤ ((2 : ℝ) ^ J) ^ 2 :=
          (sq_le_sq₀ (by positivity) (by positivity)).mpr hcut
        _ = _ := (four_power J).symm
    dsimp [E]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hd0 (k : ℕ) : 0 ≤ d k := by dsimp [d]; positivity
  have hd : Summable d :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).mul_left
      (E * (3 / 4))
  have hds : ∑' k, d k = E := by
    dsimp [d]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)]
    ring
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, d k) ≤ E := by
    rw [← hds]
    exact hd.sum_le_tsum _ (fun k _ => hd0 k)
  have hfactor (k : ℕ) : 1 - d k ≤ ‖f (J + k)‖ := by
    have hwidth : (dyadicHalfWidth (2 * R) (J + k) * z.re) ^ 2 / 6 = d k := by
      dsimp [dyadicHalfWidth, d, E]
      simp only [pow_add, div_pow, mul_pow, one_pow, four_power]
      field_simp
      <;> ring
    calc
      _ = 1 - (dyadicHalfWidth (2 * R) (J + k) * z.re) ^ 2 / 6 := by rw [hwidth]
      _ ≤ Real.sinc (dyadicHalfWidth (2 * R) (J + k) * z.re) := real_sinc_lower _
      _ ≤ |Real.sinc (dyadicHalfWidth (2 * R) (J + k) * z.re)| := le_abs_self _
      _ ≤ ‖f (J + k)‖ := by simpa [f] using sinc_real_comparison
        ((dyadicHalfWidth (2 * R) (J + k) : ℝ) * z)
  have htail (n : ℕ) : 1 - (∑ k ∈ Finset.range n, d k) ≤
      ∏ k ∈ Finset.range n, ‖f (J + k)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hs0 : 0 ≤ ∑ k ∈ Finset.range n, d k := Finset.sum_nonneg (fun k _ => hd0 k)
      have hdn : d n ≤ 1 := by
        have hh := hsum (n + 1)
        rw [Finset.sum_range_succ] at hh
        linarith
      calc
        _ ≤ (1 - ∑ k ∈ Finset.range n, d k) * (1 - d n) := by
          nlinarith [mul_nonneg hs0 (hd0 n)]
        _ ≤ _ := mul_le_mul ih (hfactor n) (sub_nonneg.mpr hdn)
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  have hhead : (|z.im| / ‖z‖) ^ J ≤ ∏ j ∈ Finset.range J, ‖f j‖ := by
    calc
      _ = ∏ _j ∈ Finset.range J, |z.im| / ‖z‖ := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => by
        exact sinc_scaled_im_comparison _ (by dsimp [dyadicHalfWidth]; positivity) z)
  have hfinite (n : ℕ) : (1 - E) * (|z.im| / ‖z‖) ^ J ≤
      ‖∏ j ∈ Finset.range (J + n), f j‖ := by
    rw [Finset.prod_range_add, norm_mul, norm_prod, norm_prod]
    have ht : 1 - E ≤ ∏ k ∈ Finset.range n, ‖f (J + k)‖ :=
      (sub_le_sub_left (hsum n) 1).trans (htail n)
    simpa only [mul_comm, Nat.add_comm] using
      mul_le_mul hhead ht (by linarith) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  rw [dyadicConvolutionDensity_fourierLaplace (2 * R) (by positivity)]
  have hprod := ((dyadic_uniform_convolution_product_ne_zero_off_real (2 * R)
    (by positivity)).2.2.1 {z} isCompact_singleton).hasProd (mem_singleton z)
  apply le_of_tendsto (hprod.tendsto_prod_nat.norm.comp (tendsto_add_atTop_nat J))
  exact Eventually.of_forall (fun n => by simpa [f, Nat.add_comm] using hfinite n)

/-- A quadratic real-coordinate tail floor for the pole-multiplied transform
of the actual native dyadic density. The inequality includes the origin. -/
theorem pole_multiplied_dyadic_floor (R : ℝ) (hR : 0 < R) (z : ℂ) (J : ℕ)
    (hcut : R * |z.re| ≤ (2 : ℝ) ^ J) :
    (1 - (R * z.re) ^ 2 / (18 * (4 : ℝ) ^ J)) * ‖z ^ 2 + 1 / 4‖ *
        (|z.im| / ‖z‖) ^ J ≤
      ‖(z ^ 2 + 1 / 4) * densityFourierLaplace (dyadicConvolutionDensity (2 * R)) z‖ := by
  have h := mul_le_mul_of_nonneg_left (density_floor R hR z J hcut)
    (norm_nonneg (z ^ 2 + 1 / 4))
  simpa only [norm_mul, mul_left_comm, mul_assoc] using h

#print axioms pole_multiplied_dyadic_floor

end D5.S3.Weil.BurnolGram.DyadicOffAxisFloor
