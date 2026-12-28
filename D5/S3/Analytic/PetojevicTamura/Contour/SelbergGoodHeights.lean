/- GID: D5/S3/Analytic/PetojevicTamura/Contour/SelbergGoodHeights
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Horizontal contour heights for real parts between minus one half and two. -/

-- Copyright (c) 2026 Google LLC. All rights reserved.
-- SPDX-License-Identifier: Apache-2.0
-- Modified port of Cryptids, commit e5f59ed70d1549a61ef8873a6fbae9268fdbd557.
-- https://github.com/google-deepmind/cryptids/tree/e5f59ed70d1549a61ef8873a6fbae9268fdbd557/Cryptids/Semantics/Riemann
-- HorizontalBounds.lean and DigammaBinet.lean, via D5/S3/Weil/ZetaExplicit/LandauUniformCutoff.lean.
-- Extends the horizontal range to Re s = -1/2 and uses functional-equation nonvanishing
-- for the negative-real-part edge in place of the RH zero exclusion.
-- License: docs/reports/licenses/cryptids-LICENSE.txt.
import D5.S3.Weil.ZetaExplicit.GoodHeights
import D5.S3.Weil.Mertens.Cryptids.DigammaBinet.Foundation
import D5.S3.Analytic.PetojevicTamura.Contour.ExplicitFinal

open Complex Set
open scoped Real
open ConjectureMachines.Semantics.Riemann.DigammaBinet

namespace LeanLab.PNTPort.ExplicitPsi1

theorem normSq_sin_add_mul_I (x y : ℝ) :
    Complex.normSq (Complex.sin ((x : ℂ) + (y : ℂ) * I)) =
      Real.sin x ^ 2 + Real.sinh y ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, zero_mul,
    add_zero, I_im, mul_one, sub_self, add_im, mul_im]
  calc
    Real.sin x * Real.cosh y * (Real.sin x * Real.cosh y) +
        (0 + Real.cos x * Real.sinh y) * (0 + Real.cos x * Real.sinh y)
      = Real.sin x ^ 2 * (Real.cosh y ^ 2 - Real.sinh y ^ 2) +
          (Real.sin x ^ 2 + Real.cos x ^ 2) * Real.sinh y ^ 2 := by ring
    _ = Real.sin x ^ 2 + Real.sinh y ^ 2 := by
      rw [Real.cosh_sq_sub_sinh_sq y, Real.sin_sq_add_cos_sq x]
      ring

/-- Exact identity for `Complex.normSq (Complex.cos ((x : ℂ) + (y : ℂ) * I))`:
for all `x y : ℝ`,
$$\operatorname{normSq}(\cos(x + y i)) = \cos^2 x + \sinh^2 y.$$ -/
theorem normSq_cos_add_mul_I (x y : ℝ) :
    Complex.normSq (Complex.cos ((x : ℂ) + (y : ℂ) * I)) =
      Real.cos x ^ 2 + Real.sinh y ^ 2 := by
  rw [Complex.cos_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.normSq_apply]
  simp only [sub_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, zero_mul,
    add_zero, I_im, mul_one, sub_self, sub_im, mul_im]
  calc
    Real.cos x * Real.cosh y * (Real.cos x * Real.cosh y) +
        (0 - Real.sin x * Real.sinh y) * (0 - Real.sin x * Real.sinh y)
      = Real.cos x ^ 2 * (Real.cosh y ^ 2 - Real.sinh y ^ 2) +
          (Real.sin x ^ 2 + Real.cos x ^ 2) * Real.sinh y ^ 2 := by ring
    _ = Real.cos x ^ 2 + Real.sinh y ^ 2 := by
      rw [Real.cosh_sq_sub_sinh_sq y, Real.sin_sq_add_cos_sq x]
      ring

/-- For `1 ≤ |y|`, `9 / 16 ≤ Real.sinh y ^ 2`. -/
theorem nine_sixteenths_le_sinh_sq_of_one_le_abs {y : ℝ} (hy : 1 ≤ |y|) :
    9 / 16 ≤ Real.sinh y ^ 2 := by
  have h_exp_ge : 2 ≤ Real.exp |y| := by
    linarith [Real.add_one_le_exp |y|]
  have h_exp_neg_le : Real.exp (-|y|) ≤ 1 / 2 := by
    have h_prod : Real.exp (-|y|) * Real.exp |y| = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h_pos : 0 < Real.exp (-|y|) := Real.exp_pos _
    nlinarith
  have h_sinh_abs : 3 / 4 ≤ Real.sinh |y| := by
    rw [Real.sinh_eq]
    linarith
  have h_sq_eq : Real.sinh y ^ 2 = Real.sinh |y| ^ 2 := by
    rcases le_or_gt 0 y with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, Real.sinh_neg, neg_sq]
  rw [h_sq_eq]
  nlinarith

/-- **Explicit Horizontal `Complex.tan` Bound (`‖tan (π * (σ + V * I) / 2)‖ ≤ 2`)**:
For all `σ : ℝ` and `V : ℝ` with `2 ≤ |V|`,
`Complex.cos (π * ((σ : ℂ) + (V : ℂ) * I) / 2) ≠ 0` and
`‖Complex.tan (π * ((σ : ℂ) + (V : ℂ) * I) / 2)‖ ≤ 2`. -/
theorem cos_ne_zero_and_norm_tan_le_two_of_two_le_abs (σ : ℝ) {V : ℝ} (hV : 2 ≤ |V|) :
    Complex.cos (π * ((σ : ℂ) + (V : ℂ) * I) / 2) ≠ 0 ∧
      ‖Complex.tan (π * ((σ : ℂ) + (V : ℂ) * I) / 2)‖ ≤ 2 := by
  set x : ℝ := Real.pi * σ / 2
  set y : ℝ := Real.pi * V / 2
  have h_arg : π * ((σ : ℂ) + (V : ℂ) * I) / 2 = (x : ℂ) + (y : ℂ) * I := by
    dsimp [x, y]
    push_cast
    ring
  rw [h_arg]
  have hy : 1 ≤ |y| := by
    have h1 : |y| = Real.pi * |V| / 2 := by
      dsimp [y]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, show |(2 : ℝ)| = 2 by norm_num]
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    nlinarith
  have h_sinh_sq := nine_sixteenths_le_sinh_sq_of_one_le_abs hy
  have h_sin_sq := normSq_sin_add_mul_I x y
  have h_cos_sq := normSq_cos_add_mul_I x y
  have h_cos_nonneg : 0 ≤ Real.cos x ^ 2 := sq_nonneg _
  have h_sin_le_one : Real.sin x ^ 2 ≤ 1 := Real.sin_sq_le_one x
  have h_cos_pos : 0 < Complex.normSq (Complex.cos ((x : ℂ) + (y : ℂ) * I)) := by linarith
  have h_cos_ne : Complex.cos ((x : ℂ) + (y : ℂ) * I) ≠ 0 :=
    Complex.normSq_pos.mp h_cos_pos
  refine ⟨h_cos_ne, ?_⟩
  rw [Complex.tan_eq_sin_div_cos, norm_div]
  have h_norm_cos_pos : 0 < ‖Complex.cos ((x : ℂ) + (y : ℂ) * I)‖ := norm_pos_iff.mpr h_cos_ne
  rw [div_le_iff₀ h_norm_cos_pos]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  linarith

/-- Corollary: `‖Complex.tan (π * ((σ : ℂ) + (V : ℂ) * I) / 2)‖ ≤ 2` for `2 ≤ |V|`. -/
theorem norm_tan_pi_mul_div_two_le_two (σ : ℝ) {V : ℝ} (hV : 2 ≤ |V|) :
    ‖Complex.tan (π * ((σ : ℂ) + (V : ℂ) * I) / 2)‖ ≤ 2 :=
  (cos_ne_zero_and_norm_tan_le_two_of_two_le_abs σ hV).2

/-- Bound on `‖Complex.log (((σ + 1 : ℝ) : ℂ) + (V : ℂ) * I)‖` for `σ ∈ [-1 / 2, 1 / 2]`:
`‖Complex.log (((σ + 1 : ℝ) : ℂ) + (V : ℂ) * I)‖ ≤ Real.log (|V| + 2) + Real.pi`. -/
theorem norm_log_horizontal_add_one_le {σ V : ℝ} (hσ : σ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖Complex.log (((σ + 1 : ℝ) : ℂ) + (V : ℂ) * I)‖ ≤ Real.log (|V| + 2) + Real.pi := by
  set w : ℂ := ((σ + 1 : ℝ) : ℂ) + (V : ℂ) * I
  have hw_re : w.re = σ + 1 := by simp [w]
  have hw_im : w.im = V := by simp [w]
  have hw_re_ge : 1 / 2 ≤ w.re := by linarith [hσ.1]
  have hw_re_le : w.re ≤ 3 / 2 := by linarith [hσ.2]
  have hw_norm_ge : 1 / 2 ≤ ‖w‖ := hw_re_ge.trans (Complex.re_le_norm w)
  have hw_norm_le : ‖w‖ ≤ |V| + 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    rw [hw_re, hw_im, abs_of_pos (by linarith : 0 < σ + 1)] at h
    linarith [hσ.2]
  have hw_norm_pos : 0 < ‖w‖ := by linarith
  have h_inv_le : (|V| + 2)⁻¹ ≤ ‖w‖ := by
    have h1 : (|V| + 2)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [abs_nonneg V])
    linarith
  have h_abs_log : |Real.log ‖w‖| ≤ Real.log (|V| + 2) := by
    rw [abs_le]
    refine ⟨?_, Real.log_le_log hw_norm_pos hw_norm_le⟩
    rw [← Real.log_inv]
    exact Real.log_le_log (by positivity) h_inv_le
  rw [Complex.log]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_I, mul_one]
  exact add_le_add h_abs_log (Complex.abs_arg_le_pi w)

/-- **Uniform Horizontal `Complex.digamma` Bound on `σ ∈ [-1 / 2, 1 / 2]` for `2 ≤ |V|`**:
For all `σ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)` and `2 ≤ |V|`,
`‖Complex.digamma ((σ : ℂ) + (V : ℂ) * I)‖ ≤ Real.log (|V| + 2) + Real.pi + 5 / 2`. -/
theorem norm_digamma_horizontal_le {σ V : ℝ} (hσ : σ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (hV : 2 ≤ |V|) :
    ‖Complex.digamma ((σ : ℂ) + (V : ℂ) * I)‖ ≤ Real.log (|V| + 2) + Real.pi + 5 / 2 := by
  set s : ℂ := (σ : ℂ) + (V : ℂ) * I
  set w : ℂ := ((σ + 1 : ℝ) : ℂ) + (V : ℂ) * I
  have h_sw : s + 1 = w := by dsimp [s, w]; push_cast; ring
  have hs_nat : ∀ m : ℕ, s ≠ -(m : ℂ) := by
    intro m hm
    have him := congrArg Complex.im hm
    have hV0 : V = 0 := by simpa [s] using him
    rw [hV0, abs_zero] at hV
    linarith
  have h_step : Complex.digamma s = (Complex.digamma w - Complex.log w) + Complex.log w - s⁻¹ := by
    have h := Complex.digamma_apply_add_one s hs_nat
    rw [h_sw] at h
    linear_combination -h
  have hw_re_ge : 1 / 2 ≤ w.re := by simp [w]; linarith [hσ.1]
  have hw_re_pos : 0 < w.re := by linarith
  have hw_norm_ge : 1 / 2 ≤ ‖w‖ := hw_re_ge.trans (Complex.re_le_norm w)
  have hs_norm_ge : 2 ≤ ‖s‖ := by
    have h : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    simp [s] at h
    linarith
  have h1 : ‖Complex.digamma w - Complex.log w‖ ≤ 2 := by
    refine (norm_digamma_sub_log_le_norm_add_re hw_re_pos).trans ?_
    have h_a : 1 / (2 * ‖w‖) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h_b : 1 / (2 * w.re) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have h2 : ‖Complex.log w‖ ≤ Real.log (|V| + 2) + Real.pi :=
    norm_log_horizontal_add_one_le hσ
  have h3 : ‖s⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, one_div]
    exact inv_anti₀ two_pos hs_norm_ge
  rw [h_step]
  have h_tri1 := norm_sub_le ((Complex.digamma w - Complex.log w) + Complex.log w) s⁻¹
  have h_tri2 := norm_add_le (Complex.digamma w - Complex.log w) (Complex.log w)
  linarith

private theorem ofReal_add_mul_I_ne_intCast (σ : ℝ) {V : ℝ} (hV : V ≠ 0) (n : ℤ) :
    (σ : ℂ) + V * I ≠ (n : ℂ) := by
  intro he
  exact hV (by simpa using congrArg Complex.im he)

private theorem horizontal_reflection {V B : ℝ}
    (hV : 2 ≤ |V|)
    (hgood : ∀ s : ℂ, (s.im = V ∨ s.im = -V) → 1 / 2 ≤ s.re → s.re ≤ 2 →
      riemannZeta s ≠ 0 ∧ ‖logDeriv riemannZeta s‖ ≤ B)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (-1 / 2 : ℝ) 2) :
    riemannZeta ((σ : ℂ) + V * I) ≠ 0 ∧
      ‖logDeriv riemannZeta ((σ : ℂ) + V * I)‖ ≤ B + Real.log (|V| + 2) + 18 := by
  let s : ℂ := (σ : ℂ) + V * I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = V := by simp [s]
  have h1s_re : (1 - s).re = 1 - σ := by simp [hs_re]
  have h1s_im : (1 - s).im = -V := by simp [hs_im]
  have hV₀ : V ≠ 0 := by
    intro hz
    norm_num [hz] at hV
  have hlog : 0 ≤ Real.log (|V| + 2) := Real.log_nonneg (by linarith [abs_nonneg V])
  change riemannZeta s ≠ 0 ∧ ‖logDeriv riemannZeta s‖ ≤ _
  by_cases hr : 1 / 2 ≤ σ
  · obtain ⟨hz, hn⟩ := hgood s (Or.inl hs_im) (by rwa [hs_re]) (by simpa [hs_re] using hσ.2)
    exact ⟨hz, hn.trans (by linarith)⟩
  have hs_int (n : ℤ) : s ≠ n := ofReal_add_mul_I_ne_intCast σ hV₀ n
  have hreflected := hgood (1 - s) (Or.inr h1s_im) (by rw [h1s_re]; linarith)
    (by rw [h1s_re]; linarith [hσ.1])
  have hz : riemannZeta s ≠ 0 := by
    intro hz
    apply hreflected.1
    have hs_nat (n : ℕ) : s ≠ -(n : ℂ) := by
      simpa using hs_int (-(n : ℤ))
    rw [riemannZeta_one_sub hs_nat (by simpa using hs_int 1), hz, mul_zero]
  refine ⟨hz, ?_⟩
  have hrefl := hreflected.2
  have hlogp : ‖Complex.log (2 * π)‖ ≤ 7 := by
    have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show (2 * π : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_log hp.le, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.log_pos (by linarith [Real.pi_gt_three]))]
    linarith [Real.log_le_sub_one_of_pos hp, Real.pi_lt_four]
  have hd : ‖digamma s‖ ≤ Real.log (|V| + 2) + 7 := by
    have hd := norm_digamma_horizontal_le (V := V) ⟨hσ.1, le_of_not_ge hr⟩ hV
    linarith [Real.pi_lt_four]
  have ht : ‖(π : ℂ) / 2 * Complex.tan (π * s / 2)‖ ≤ 4 := by
    rw [norm_mul, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_ofNat]
    have ht := norm_tan_pi_mul_div_two_le_two σ hV
    calc
      _ ≤ Real.pi / 2 * 2 := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := by linarith [Real.pi_lt_four]
  rw [logDeriv_riemannZeta_one_sub hs_int hz]
  have h₁ := norm_add_le (-logDeriv riemannZeta (1 - s)) (Complex.log (2 * π))
  have h₂ := norm_sub_le (-logDeriv riemannZeta (1 - s) + Complex.log (2 * π)) (digamma s)
  have h₃ := norm_add_le (-logDeriv riemannZeta (1 - s) + Complex.log (2 * π) - digamma s)
    (π / 2 * Complex.tan (π * s / 2))
  rw [norm_neg] at h₁
  linarith

theorem goodHorizontalHeights : GoodHorizontalHeights := by
  obtain ⟨C, hC, T, hT⟩ := Zeta23.WeilEF.good_heights
  refine ⟨4 * C + 20, by positivity, T, fun n => ?_⟩
  obtain ⟨hlo, hhi, hgood⟩ := hT n
  refine ⟨⟨hlo, by linarith⟩, fun σ hσ y hy => ?_⟩
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have ha : |y| = T n := by
    have hp : 0 ≤ T n := by linarith
    rcases hy with hy | hy
    · rw [hy, abs_of_nonneg hp]
    · rw [Set.mem_singleton_iff] at hy
      rw [hy, abs_neg, abs_of_nonneg hp]
  have hs : ∀ s : ℂ, (s.im = y ∨ s.im = -y) → 1 / 2 ≤ s.re → s.re ≤ 2 →
      riemannZeta s ≠ 0 ∧
        ‖logDeriv riemannZeta s‖ ≤ C * Real.log ((n : ℝ) + 10) ^ 2 := by
    intro s him h1 h2
    apply hgood s _ h1 h2
    rcases hy with hy | hy
    · simpa only [hy] using him
    · rw [Set.mem_singleton_iff] at hy
      simpa only [hy, neg_neg, or_comm] using him
  obtain ⟨hne, hbound⟩ := horizontal_reflection (V := y) (by rw [ha]; linarith) hs hσ
  refine ⟨hne, ?_⟩
  rw [← logDeriv_apply]
  have hL : 1 ≤ Real.log ((n : ℝ) + 7) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_three])
  have hlog : Real.log ((n : ℝ) + 10) ≤ 2 * Real.log ((n : ℝ) + 7) := by
    calc
      _ ≤ Real.log (2 * ((n : ℝ) + 7)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log ((n : ℝ) + 7) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hylog : Real.log (|y| + 2) ≤ Real.log ((n : ℝ) + 10) := by
    rw [ha]
    exact Real.log_le_log (by linarith) (by linarith)
  apply hbound.trans
  have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ (n : ℝ) + 10)) hlog 2
  have hCbound := mul_le_mul_of_nonneg_left hsq hC.le
  have hl2 := le_mul_of_one_le_right (by linarith : 0 ≤ Real.log ((n : ℝ) + 7)) hL
  nlinarith

end LeanLab.PNTPort.ExplicitPsi1
