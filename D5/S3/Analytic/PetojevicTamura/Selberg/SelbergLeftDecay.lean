/- GID: D5/S3/Analytic/PetojevicTamura/Selberg/SelbergLeftDecay
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Selberg Left Decay. -/

-- Copyright (c) 2026 Google LLC. All rights reserved.
-- Copyright 2026 Steve Hubbard. SPDX-License-Identifier: Apache-2.0
-- Modified port of Cryptids (e5f59ed70d1549a61ef8873a6fbae9268fdbd557),
-- Cryptids/Semantics/Riemann/DigammaBinet.lean, via the D5 port.
-- GoldbachLean origin: https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/PNTPort/ExplicitPsi1/Edges.lean
-- Specializes to Re s = -1/2 and x = 1, sharpening the denominator estimate.
-- Licenses: docs/reports/licenses/cryptids-LICENSE.txt and docs/reports/third-party/goldbach-lean/.
/-
The functional-equation argument follows the vertical estimate in
D5/S3/Weil/Mertens/Cryptids/DigammaBinet.lean at trureturing
58ef3c7bba834ebbe82fef361962342be169b9cb, adapted from the Apache-2.0
Cryptids source, Copyright (c) 2026 Google LLC. All rights reserved.
This specialization changes the real part to -1/2 and uses the exact Selberg kernel.
The quotient estimate follows Steve Hubbard, GoldbachLean (Apache-2.0),
ExplicitPsi1.Edges.left_bound at 05fe86a4649a4bb2728244a8805ec6bbc822d250,
with x specialized to 1 and the lower bound sharpened to (1 + |t|)^2 / 8.
Licenses: docs/reports/licenses/cryptids-LICENSE.txt and docs/reports/third-party/goldbach-lean/.
-/
import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergSupply
import D5.S3.Weil.Mertens.Cryptids.DigammaBinet.Foundation

namespace PetojevicTamura.SelbergPort

open Complex
open scoped Real
open ConjectureMachines.Semantics.Riemann.DigammaBinet

private theorem sl_re (t : ℝ) : (sl t).re = -1 / 2 := by
  simp [sl]

private theorem sl_im (t : ℝ) : (sl t).im = t := by
  simp [sl]

private theorem sl_ne_intCast (t : ℝ) (n : ℤ) : sl t ≠ (n : ℂ) := by
  intro h
  have hr := congrArg Complex.re h
  rw [sl_re, intCast_re] at hr
  have hi : (2 * n : ℤ) = -1 := by
    exact_mod_cast (by linarith : 2 * (n : ℝ) = -1)
  omega

private theorem sl_ne_neg_natCast (t : ℝ) (n : ℕ) : sl t ≠ -(n : ℂ) := by
  simpa only [Int.cast_neg, Int.cast_natCast] using sl_ne_intCast t (-(n : ℤ))

theorem leftLine_zeta_ne_zero (t : ℝ) : riemannZeta (sl t) ≠ 0 := by
  have hr : 1 < (1 - sl t).re := by rw [sub_re, one_re, sl_re]; norm_num
  have h₁ : sl t ≠ 1 := by simpa using sl_ne_intCast t 1
  intro hz
  apply riemannZeta_ne_zero_of_one_lt_re hr
  rw [riemannZeta_one_sub (sl_ne_neg_natCast t) h₁, hz, mul_zero]

theorem leftLine_norm_denominator (t : ℝ) :
    ‖sl t * (sl t + 1)‖ = t ^ 2 + 1 / 4 := by
  have hnorm : Complex.normSq (sl t) = t ^ 2 + 1 / 4 := by
    rw [Complex.normSq_apply, sl_re, sl_im]
    ring
  have hshift : Complex.normSq (sl t + 1) = Complex.normSq (sl t) := by
    rw [Complex.normSq_apply, Complex.normSq_apply, add_re, add_im, one_re, one_im, sl_re]
    ring
  have heq : ‖sl t + 1‖ = ‖sl t‖ := by
    rw [Complex.norm_def, Complex.norm_def, hshift]
  rw [norm_mul, heq, ← pow_two, ← Complex.normSq_eq_norm_sq, hnorm]

theorem leftLine_denominator_ne_zero (t : ℝ) : sl t * (sl t + 1) ≠ 0 := by
  apply norm_pos_iff.mp
  rw [leftLine_norm_denominator]
  positivity

private theorem leftLine_norm_tan (t : ℝ) : ‖Complex.tan (π * sl t / 2)‖ = 1 := by
  let z : ℂ := π * sl t / 2
  let x : ℝ := -Real.pi / 4
  let y : ℝ := Real.pi * t / 2
  have hz : z = (x : ℂ) + (y : ℂ) * I := by
    dsimp [z, x, y, sl]
    push_cast
    ring
  have hcos : Real.cos (2 * x) = 0 := by
    rw [show 2 * x = -(Real.pi / 2) by dsimp [x]; ring, Real.cos_neg, Real.cos_pi_div_two]
  have hdiff := normSq_cos_sub_normSq_sin x y
  rw [← hz, hcos, sub_eq_zero] at hdiff
  have hne : Complex.cos z ≠ 0 := by
    intro h
    have hs : Complex.sin z = 0 := by
      apply normSq_eq_zero.mp
      rw [← hdiff, h, map_zero]
    have htrig := Complex.sin_sq_add_cos_sq z
    simp [hs, h] at htrig
  have hnorm : ‖Complex.sin z‖ = ‖Complex.cos z‖ := by
    rw [Complex.norm_def, Complex.norm_def, hdiff]
  change ‖Complex.tan z‖ = 1
  rw [Complex.tan_eq_sin_div_cos, norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hne)]

private theorem leftLine_norm_digamma (t : ℝ) :
    ‖Complex.digamma (sl t)‖ ≤ Real.log (1 + ‖t‖) + (Real.pi + 6) := by
  let s := sl t
  let w := s + 1
  have hwre : w.re = 1 / 2 := by dsimp [w, s]; rw [sl_re]; norm_num
  have hwim : w.im = t := by simp [w, s, sl_im]
  have hwlo : 1 / 2 ≤ ‖w‖ := by simpa [hwre] using Complex.re_le_norm w
  have hwhi : ‖w‖ ≤ 1 + ‖t‖ := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    rw [hwre, hwim, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    linarith [h, Real.norm_eq_abs t]
  have hwpos : 0 < ‖w‖ := by linarith
  have hlog_upper := Real.log_le_log hwpos hwhi
  have hlog_lower := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hwlo
  rw [one_div, Real.log_inv] at hlog_lower
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlog_pos : 0 ≤ Real.log (1 + ‖t‖) := Real.log_nonneg (by simp)
  have habs : |Real.log ‖w‖| ≤ Real.log (1 + ‖t‖) + 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hlog : ‖Complex.log w‖ ≤ Real.log (1 + ‖t‖) + 1 + Real.pi := by
    rw [← Complex.re_add_im (Complex.log w), Complex.log_re, Complex.log_im]
    refine (norm_add_le _ _).trans ?_
    simpa only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_I, mul_one] using
      add_le_add habs (Complex.abs_arg_le_pi w)
  have hbinet : ‖Complex.digamma w - Complex.log w‖ ≤ 3 := by
    refine (norm_digamma_sub_log_le_two_add_pi_div_four_norm (by rw [hwre]; norm_num)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  have hslo : 1 / 2 ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    dsimp [s] at h
    rw [sl_re] at h
    norm_num at h
    exact h
  have hinv : ‖s⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hslo
  have hrec : Complex.digamma w = Complex.digamma s + s⁻¹ :=
    Complex.digamma_apply_add_one s (sl_ne_neg_natCast t)
  have heq : Complex.digamma s = (Complex.digamma w - Complex.log w) + Complex.log w - s⁻¹ := by
    linear_combination -hrec
  change ‖Complex.digamma s‖ ≤ _
  rw [heq]
  have h₁ := norm_sub_le ((Complex.digamma w - Complex.log w) + Complex.log w) s⁻¹
  have h₂ := norm_add_le (Complex.digamma w - Complex.log w) (Complex.log w)
  linarith

/-- Uniform logarithmic growth of the numerator at the precise Selberg abscissa. -/
theorem leftLine_norm_logDeriv (t : ℝ) :
    ‖logDeriv riemannZeta (sl t)‖ ≤ Real.log (1 + ‖t‖) +
      (‖logDeriv riemannZeta (3 / 2 : ℂ)‖ + ‖Complex.log (2 * π)‖ +
        (Real.pi + 6) + ‖(π : ℂ) / 2‖) := by
  let s := sl t
  have hre : (1 - s).re = 3 / 2 := by dsimp [s]; rw [sl_re]; norm_num
  have hreflect := norm_logDeriv_riemannZeta_le_of_one_lt_re (z := 1 - s) (by rw [hre]; norm_num)
  rw [hre, ofReal_div, ofReal_ofNat, ofReal_ofNat] at hreflect
  have hf := logDeriv_riemannZeta_one_sub (sl_ne_intCast t) (leftLine_zeta_ne_zero t)
  change logDeriv riemannZeta s = _ at hf
  change ‖logDeriv riemannZeta s‖ ≤ _
  rw [hf]
  have h₁ := norm_add_le (-logDeriv riemannZeta (1 - s)) (Complex.log (2 * π))
  have h₂ := norm_sub_le (-logDeriv riemannZeta (1 - s) + Complex.log (2 * π)) (Complex.digamma s)
  have h₃ := norm_add_le (-logDeriv riemannZeta (1 - s) + Complex.log (2 * π) - Complex.digamma s)
    (π / 2 * Complex.tan (π * s / 2))
  have htan : ‖(π : ℂ) / 2 * Complex.tan (π * s / 2)‖ = ‖(π : ℂ) / 2‖ := by
    rw [norm_mul, leftLine_norm_tan t, mul_one]
  rw [norm_neg] at h₁
  rw [htan] at h₃
  have hd := leftLine_norm_digamma t
  change ‖Complex.digamma s‖ ≤ _ at hd
  linarith

/-- The unconditional supplier of the exact Selberg left-line decay premise. -/
theorem leftLineDecay : LeftLineDecay := by
  let B : ℝ := ‖logDeriv riemannZeta (3 / 2 : ℂ)‖ + ‖Complex.log (2 * π)‖ +
    (Real.pi + 6) + ‖(π : ℂ) / 2‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨8 * (B + 2), by positivity, fun t => ?_⟩
  let u : ℝ := 1 + ‖t‖
  have hu₁ : 1 ≤ u := by simp [u]
  have hu : 0 < u := by positivity
  have hden : u ^ 2 / 8 ≤ ‖sl t * (sl t + 1)‖ := by
    rw [leftLine_norm_denominator]
    dsimp [u]
    nlinarith [sq_nonneg (2 * |t| - 1), sq_abs t, sq_nonneg t]
  have hlog : Real.log u ≤ u ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div hu.le (by norm_num)
  have hpow : 1 ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow hu₁ (by norm_num)
  have hnum : ‖logDeriv riemannZeta (sl t)‖ ≤ (B + 2) * u ^ (1 / 2 : ℝ) := by
    have h := leftLine_norm_logDeriv t
    change ‖logDeriv riemannZeta (sl t)‖ ≤ Real.log u + B at h
    nlinarith [mul_nonneg hB (sub_nonneg.mpr hpow)]
  have hsplit : u ^ (-(3 / 2 : ℝ)) = u ^ (1 / 2 : ℝ) / u ^ 2 := by
    rw [show -(3 / 2 : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub hu, Real.rpow_two]
  change ‖Fg (sl t)‖ ≤ 8 * (B + 2) * u ^ (-(3 / 2 : ℝ))
  rw [Fg, norm_div, norm_neg, ← logDeriv_apply, hsplit]
  calc
    _ ≤ ((B + 2) * u ^ (1 / 2 : ℝ)) / (u ^ 2 / 8) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := by rw [div_div_eq_mul_div, mul_div_assoc]; ring

end PetojevicTamura.SelbergPort
