/- GID: D5/S3/Analytic/Polynomial/DencilRightBound
   generality: P
   mirror-B: none
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Analytic lower bounds for the Chebyshev partial sums at the right endpoint. -/

module

public import D5.S3.Analytic.Polynomial.DencilRightSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytic bounds on the right interval for Dencil's endpoint minimum
-/

open Finset Filter
open scoped Topology

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

public noncomputable section

private def sineLimit (θ : ℝ) : ℝ :=
  Real.cos θ * (Real.pi - θ) / 2 + Real.sin θ * Real.log (2 * Real.sin (θ / 2))

private theorem chebyshevPartial_mul_sin (i : ℕ) (θ : ℝ) :
    chebyshevPartial i (Real.cos θ) * Real.sin θ =
      ∑ j ∈ range i, Real.sin (((j : ℝ) + 1) * θ) / ((j : ℝ) + 2) := by
  rw [chebyshevPartial, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [div_mul_eq_mul_div, Polynomial.Chebyshev.U_real_cos]
  norm_cast

private theorem sineLimit_sub_partial_le {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (i : ℕ) :
    sineLimit θ - chebyshevPartial i (Real.cos θ) * Real.sin θ ≤
      1 / (Real.sin (θ / 2) * ((i : ℝ) + 2)) := by
  have hl := ((tendsto_sine_partial hθ hπ).comp (tendsto_add_atTop_nat i)).sub_const
    (chebyshevPartial i (Real.cos θ) * Real.sin θ)
  apply le_of_tendsto' hl
  intro n
  simp only [Function.comp_apply, chebyshevPartial_mul_sin]
  rw [Nat.add_comm, sum_range_add, add_sub_cancel_left]
  simpa only [Nat.cast_add, add_comm n] using
    (le_abs_self _).trans (abs_sine_tail_le hθ hπ i n)

private theorem chebyshevPartial_two (x : ℝ) : chebyshevPartial 2 x = 1 / 2 + 2 * x / 3 := by
  norm_num [chebyshevPartial, sum_range_succ, Polynomial.Chebyshev.U_zero,
    Polynomial.Chebyshev.U_one]

/-- At the endpoint every added term is nonnegative. -/
theorem chebyshevPartial_one_ge {i : ℕ} (hi : 2 ≤ i) :
    (71 : ℝ) / 100 ≤ chebyshevPartial i 1 := by
  unfold chebyshevPartial
  calc
    _ ≤ chebyshevPartial 2 1 := by rw [chebyshevPartial_two]; norm_num
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hi)
      intro j _ _
      rw [Polynomial.Chebyshev.U_eval_one]
      push_cast
      positivity

private theorem chebyshevPartial_ge_of_mul_angle_le_pi {i : ℕ} {θ : ℝ}
    (hi : 2 ≤ i) (hθ : 0 < θ) (hc : 9 / 10 ≤ Real.cos θ)
    (hπ : θ < Real.pi) (hiθ : (i : ℝ) * θ ≤ Real.pi) :
    (71 : ℝ) / 100 ≤ chebyshevPartial i (Real.cos θ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hπ
  calc
    _ ≤ chebyshevPartial 2 (Real.cos θ) := by rw [chebyshevPartial_two]; linarith
    _ ≤ _ := by
      apply le_of_mul_le_mul_right _ hs
      rw [chebyshevPartial_mul_sin, chebyshevPartial_mul_sin]
      apply sum_le_sum_of_subset_of_nonneg (range_mono hi)
      intro j hj _
      apply div_nonneg _ (by positivity)
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      apply le_trans ?_ hiθ
      gcongr
      exact_mod_cast (mem_range.mp hj : j < i)

private theorem neg_log_loss_le {r : ℝ} (hr : 0 < r) :
    -(37 : ℝ) / 100 ≤ r * Real.log r := by
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos (Real.exp_pos (1 : ℝ)) hr))
  rw [Real.log_inv, Real.log_mul he.ne' hr.ne', Real.log_exp] at h
  have hm := mul_le_mul_of_nonneg_left h hr.le
  have hf : r * ((Real.exp 1 * r)⁻¹ - 1) = (Real.exp 1)⁻¹ - r := by
    field_simp
  rw [hf] at hm
  have hb : (Real.exp 1)⁻¹ < 37 / 100 := by
    rw [← one_div, div_lt_iff₀ he]
    linarith [Real.exp_one_gt_d9]
  linarith

private theorem short_angle_log_loss {θ : ℝ} (hθ : 0 < θ) (hupper : θ ≤ 3 / 8) :
    -(37 : ℝ) / 100 ≤ Real.sin θ * Real.log (2 * Real.sin (θ / 2)) := by
  let r := 2 * Real.sin (θ / 2)
  have hr : 0 < r := by
    dsimp [r]
    exact mul_pos (by norm_num)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three]))
  have hr₁ : r ≤ 1 := by
    dsimp [r]
    linarith [Real.sin_lt (show 0 < θ / 2 by linarith)]
  have hsin : Real.sin θ ≤ r := by
    rw [show Real.sin θ = r * Real.cos (θ / 2) by
      simpa only [r, show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)]
    exact mul_le_of_le_one_right hr.le (Real.cos_le_one _)
  exact (neg_log_loss_le hr).trans
    (mul_le_mul_of_nonpos_right hsin (Real.log_nonpos hr.le hr₁))

/-- The lower bound holds at every positive angle up to `3/8` for every index at least two. -/
theorem chebyshevPartial_cos_ge_of_angle_le {i : ℕ} {θ : ℝ} (hi : 2 ≤ i)
    (hθ : 0 < θ) (hupper : θ ≤ 3 / 8) :
    (71 : ℝ) / 100 ≤ chebyshevPartial i (Real.cos θ) := by
  have hπ : θ < Real.pi := by linarith [Real.pi_gt_three]
  have hcos : (929 : ℝ) / 1000 ≤ Real.cos θ := by
    have hp : θ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by gcongr
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  by_cases hsmall : (i : ℝ) * θ ≤ Real.pi
  · exact chebyshevPartial_ge_of_mul_angle_le_pi hi hθ (by linarith) hπ hsmall
  · have hsin := Real.sin_pos_of_pos_of_lt_pi hθ hπ
    have hhalf : (497 : ℝ) / 1000 * θ ≤ Real.sin (θ / 2) := by
      have hsq : (θ / 2) ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ θ / 2 by positivity)
      linarith [Real.sin_gt_sub_cube (show 0 < θ / 2 by positivity),
        show (θ / 2) ^ 3 = (θ / 2) * (θ / 2) ^ 2 by ring]
    have hlarge : (3.14 : ℝ) ≤ ((i : ℝ) + 2) * θ := by
      nlinarith [Real.pi_gt_d2, lt_of_not_ge hsmall]
    have hden : (497 : ℝ) / 1000 * 3.14 ≤
        Real.sin (θ / 2) * ((i : ℝ) + 2) := by
      calc
        _ ≤ (497 / 1000 : ℝ) * (((i : ℝ) + 2) * θ) := by gcongr
        _ = (497 / 1000 : ℝ) * θ * ((i : ℝ) + 2) := by ring
        _ ≤ _ := by gcongr
    have htail : 1 / (Real.sin (θ / 2) * ((i : ℝ) + 2)) ≤ 641 / 1000 := by
      rw [div_le_iff₀ (by linarith : 0 < Real.sin (θ / 2) * ((i : ℝ) + 2))]
      linarith
    have hmain : (929 / 1000 : ℝ) * (3.14 - 3 / 8) / 2 ≤
        Real.cos θ * (Real.pi - θ) / 2 := by
      gcongr
      linarith [Real.pi_gt_d2]
    have hbound := (sineLimit_sub_partial_le hθ hπ i).trans htail
    unfold sineLimit at hbound
    apply le_of_mul_le_mul_right _ hsin
    linarith [short_angle_log_loss hθ hupper, Real.sin_lt hθ]

end
end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
