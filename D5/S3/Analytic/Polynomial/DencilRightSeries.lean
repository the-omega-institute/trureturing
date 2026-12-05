/- GID: D5/S3/Analytic/Polynomial/DencilRightSeries
   generality: P
   mirror-B: none
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The unit-circle logarithmic series and its reciprocal-weighted tail bound. -/

module

public import D5.S3.Analytic.Polynomial.DencilLagAbel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The sine series for Dencil's Chebyshev partial sums

Summation by parts bounds finite tails on the unit circle. Abel's limit theorem
then identifies the limit of the sine sums with the imaginary part of the
logarithmic series.
-/

open Finset Filter
open scoped Topology
open Complex (I)

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

public noncomputable section

private theorem norm_sum_pow_le {z : ℂ} (hz : ‖z‖ = 1) (hz₁ : z ≠ 1) (p n : ℕ) :
    ‖∑ j ∈ range n, z ^ (p + j)‖ ≤ 2 / ‖z - 1‖ := by
  simp_rw [pow_add, ← mul_sum, norm_mul, norm_pow, hz, one_pow, one_mul]
  rw [geom_sum_eq hz₁, norm_div]
  gcongr
  calc
    ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

private theorem norm_weighted_pow_tail_le {z : ℂ} (hz : ‖z‖ = 1) (hz₁ : z ≠ 1)
    (p n : ℕ) :
    ‖∑ j ∈ range n, z ^ (p + j + 1) / ((p : ℝ) + j + 2 : ℝ)‖ ≤
      (2 / ‖z - 1‖) / ((p : ℝ) + 2) := by
  let w (j : ℕ) : ℝ := 1 / ((p : ℝ) + j + 2)
  let a (j : ℕ) : ℂ := z ^ (p + j + 1)
  let C : ℝ := 2 / ‖z - 1‖
  have hw (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  have hd (j : ℕ) : 0 ≤ w j - w (j + 1) := by
    apply sub_nonneg.mpr
    simp only [w, Nat.cast_add, Nat.cast_one]
    gcongr
    linarith
  have hS (m : ℕ) : ‖∑ j ∈ range m, a j‖ ≤ C := by
    simpa only [a, C, Nat.add_right_comm p] using norm_sum_pow_le hz hz₁ (p + 1) m
  have he (j : ℕ) : w j • a j = z ^ (p + j + 1) / ((p : ℝ) + j + 2 : ℝ) := by
    simp [w, a, Complex.real_smul, div_eq_mul_inv, mul_comm]
  simp_rw [← he]
  rw [div_eq_mul_inv (2 / ‖z - 1‖), ← one_div]
  suffices ‖∑ j ∈ range n, w j • a j‖ ≤ C * w 0 by simpa [C, w] using this
  cases n with
  | zero => simpa using mul_nonneg (by dsimp [C]; positivity) (hw 0)
  | succ n =>
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel]
    have ht : (∑ j ∈ range n, (w j - w (j + 1))) = w 0 - w n := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; ring
    calc
      _ ≤ ‖w n • ∑ j ∈ range (n + 1), a j‖ +
          ∑ j ∈ range n, ‖(w (j + 1) - w j) • ∑ k ∈ range (j + 1), a k‖ :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ w n * C + ∑ j ∈ range n, (w j - w (j + 1)) * C := by
        simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n),
          abs_sub_comm (w (_ + 1)) (w _), abs_of_nonneg (hd _)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hS _) (hw _))
          (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hS _) (hd j))
      _ = C * w 0 := by rw [← sum_mul, ht]; ring

private theorem norm_circle_sub_one {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) :
    ‖Complex.exp ((θ : ℂ) * I) - 1‖ = 2 * Real.sin (θ / 2) := by
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_of_pos]
  exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

private theorem im_weighted_circle_pow (θ : ℝ) (j : ℕ) (d : ℝ) :
    (Complex.exp ((θ : ℂ) * I) ^ j / (d : ℂ)).im = Real.sin ((j : ℝ) * θ) / d := by
  rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add, Complex.exp_ofReal_mul_I_im, div_eq_mul_inv]

/-- The sine tail of length `n` after the first `p` terms, bounded uniformly in `n`. -/
theorem abs_sine_tail_le {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (p n : ℕ) :
    |∑ j ∈ range n, Real.sin (((p : ℝ) + j + 1) * θ) / ((p : ℝ) + j + 2)| ≤
      1 / (Real.sin (θ / 2) * ((p : ℝ) + 2)) := by
  have hsin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hz₁ : Complex.exp ((θ : ℂ) * I) ≠ 1 := by
    intro h
    have := norm_circle_sub_one hθ hπ
    rw [h, sub_self, norm_zero] at this
    linarith
  have h := norm_weighted_pow_tail_le (Complex.norm_exp_ofReal_mul_I θ) hz₁ p n
  rw [norm_circle_sub_one hθ hπ] at h
  have him := Complex.abs_im_le_norm
    (∑ j ∈ range n, Complex.exp ((θ : ℂ) * I) ^ (p + j + 1) /
      (((p : ℝ) + j + 2 : ℝ) : ℂ))
  simp only [Complex.im_sum, im_weighted_circle_pow, Nat.cast_add, Nat.cast_one] at him
  refine him.trans (h.trans_eq ?_)
  field_simp

private theorem tendsto_weighted_circle_pow {z : ℂ} (hz : ‖z‖ = 1) (hzre : z.re < 1) :
    Tendsto (fun n => ∑ j ∈ range n, z ^ (j + 1) / ((j : ℝ) + 2 : ℝ)) atTop
      (𝓝 ((-Complex.log (1 - z) - z) / z)) := by
  let f (j : ℕ) : ℂ := z ^ (j + 1) / ((j : ℝ) + 2 : ℝ)
  have hz₁ : z ≠ 1 := by intro h; simp [h] at hzre
  have hz₀ : z ≠ 0 := by intro h; simp [h] at hz
  have hw : Antitone (fun j : ℕ => 1 / ((j : ℝ) + 2)) := by
    intro a b hab
    change 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2)
    gcongr
  have hzero : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hc := hw.cauchySeq_series_mul_of_tendsto_zero_of_bounded hzero
    (fun n => by simpa only [Nat.add_comm] using norm_sum_pow_le hz hz₁ 1 n)
  have hc' : CauchySeq (fun n => ∑ j ∈ range n, f j) := by
    simpa [f, Complex.real_smul, div_eq_mul_inv, mul_comm] using hc
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc'
  have ha := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hl
  change Tendsto (fun r : ℝ => ∑' j, f j * (r : ℂ) ^ j) (𝓝[<] 1) (𝓝 l) at ha
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hzr : Tendsto (fun r : ℝ => z * (r : ℂ)) (𝓝[<] 1) (𝓝 z) := by
    simpa only [mul_one] using hr.const_mul z
  have hslit : 1 - z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using sub_pos.mpr hzre
  have hlog := ((tendsto_const_nhds.sub hzr).clog hslit).neg.sub hzr
  have ha' : Tendsto (fun r : ℝ => z * (r : ℂ) ^ 2 * ∑' j, f j * (r : ℂ) ^ j)
      (𝓝[<] 1) (𝓝 (z * l)) := by
    simpa only [one_pow, mul_one] using (((hr.pow 2).const_mul z).mul ha)
  have he : (fun r : ℝ => z * (r : ℂ) ^ 2 * ∑' j, f j * (r : ℂ) ^ j) =ᶠ[𝓝[<] 1]
      fun r => -Complex.log (1 - z * (r : ℂ)) - z * (r : ℂ) := by
    have hrange : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hrange] with r h
    have hnorm : ‖z * (r : ℂ)‖ < 1 := by
      simpa [norm_mul, hz, Complex.norm_real, abs_of_pos h.1] using h.2
    have hs := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log' hnorm)
    simp only [sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at hs
    rw [← tsum_mul_left, ← hs.tsum_eq]
    apply tsum_congr
    intro j
    simp only [f, Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, add_assoc, one_add_one_eq_two]
    rw [mul_pow, pow_add (r : ℂ) j 2]
    change _ = z ^ (j + 1 + 1) * ((r : ℂ) ^ j * (r : ℂ) ^ 2) / _
    rw [pow_succ z (j + 1)]
    ring
  have hlz := tendsto_nhds_unique (ha'.congr' he) hlog
  have hval : l = (-Complex.log (1 - z) - z) / z := by
    apply (eq_div_iff hz₀).mpr
    simpa only [mul_comm l] using hlz
  simpa only [hval] using hl

private theorem log_one_sub_circle {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) :
    Complex.log (1 - Complex.exp ((θ : ℂ) * I)) =
      (Real.log (2 * Real.sin (θ / 2)) : ℂ) + (((θ - Real.pi) / 2 : ℝ) : ℂ) * I := by
  let r := 2 * Real.sin (θ / 2)
  let a := (θ - Real.pi) / 2
  have hr : 0 < r :=
    mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have ha : a = -(Real.pi / 2 - θ / 2) := by dsimp [a]; ring
  have hcos : Real.cos a = Real.sin (θ / 2) := by
    rw [ha, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin : Real.sin a = -Real.cos (θ / 2) := by
    rw [ha, Real.sin_neg, Real.sin_pi_div_two_sub]
  have h₂ : 2 * (θ / 2) = θ := by ring
  have hfac : 1 - Complex.exp ((θ : ℂ) * I) = (r : ℂ) * Complex.exp ((a : ℂ) * I) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, hcos, r]
      rw [show Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 by
        simpa only [h₂] using Real.cos_two_mul_eq_one_sub (θ / 2)]
      ring
    · simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_sub, Complex.exp_ofReal_mul_I_im, hsin, r]
      rw [show Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) by
        simpa only [h₂] using Real.sin_two_mul (θ / 2)]
      ring
  rw [hfac, Complex.log_ofReal_mul hr (Complex.exp_ne_zero _), Complex.log_exp]
  · simp only [Complex.mul_I_im, Complex.ofReal_re]; dsimp [a]; linarith
  · simp only [Complex.mul_I_im, Complex.ofReal_re]; dsimp [a]; linarith

/-- Ordinary partial sums of the sine series converge to the logarithmic closed form. -/
theorem tendsto_sine_partial {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) :
    Tendsto (fun n => ∑ j ∈ range n, Real.sin (((j : ℝ) + 1) * θ) / ((j : ℝ) + 2))
      atTop (𝓝 (Real.cos θ * (Real.pi - θ) / 2 +
        Real.sin θ * Real.log (2 * Real.sin (θ / 2)))) := by
  let z := Complex.exp ((θ : ℂ) * I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hzre : z.re < 1 := by
    dsimp [z]
    rw [Complex.exp_ofReal_mul_I_re, show θ = 2 * (θ / 2) by ring,
      Real.cos_two_mul_eq_one_sub]
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := θ / 2) (by linarith) (by linarith)
    nlinarith
  have h := Complex.continuous_im.continuousAt.tendsto.comp (tendsto_weighted_circle_pow hz hzre)
  change Tendsto (fun n => (∑ j ∈ range n, z ^ (j + 1) / ((j : ℝ) + 2 : ℝ)).im)
    atTop (𝓝 ((-Complex.log (1 - z) - z) / z).im) at h
  simp only [Complex.im_sum, z, im_weighted_circle_pow, Nat.cast_add, Nat.cast_one] at h
  convert h using 2
  rw [log_one_sub_circle hθ hπ, sub_div, div_self (Complex.exp_ne_zero _),
    Complex.sub_im, Complex.one_im, sub_zero, Complex.div_im]
  simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
    zero_add, neg_zero, add_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I, one_pow, div_one]
  ring

end
end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
