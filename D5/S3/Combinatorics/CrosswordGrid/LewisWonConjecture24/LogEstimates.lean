/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/LogEstimates
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Logarithmic lower estimates for products and discounted factors. -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace LogEstimates

/-- A quadratic lower bound for the logarithm of a factor with a small deficit. -/
private theorem neg_sub_two_mul_sq_le_log_one_sub {x : ℝ} (hx : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
  have hp : 0 < 1 - x := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [inv_eq_one_div, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  apply (div_le_iff₀ hp).2
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith [hx])]

/-- Sum the linear deficits and their quadratic error over a finite product. -/
private theorem log_prod_one_sub_lower {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, x i ≤ 1 / 2) :
    (∑ i ∈ s, (-x i - 2 * x i ^ 2)) ≤ Real.log (∏ i ∈ s, (1 - x i)) := by
  rw [Real.log_prod (fun i hi => ne_of_gt (show 0 < 1 - x i by linarith [hx i hi]))]
  exact Finset.sum_le_sum fun i hi => neg_sub_two_mul_sq_le_log_one_sub (hx i hi)

private theorem sub_sq_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 ≤ Real.log (1 + x) := by
  have hp : 0 < 1 + x := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  rw [inv_eq_one_div, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  apply (div_le_iff₀ hp).2
  nlinarith [mul_nonneg (sq_nonneg x) hx]

/-- A logarithmic lower estimate for inserting an edge with activity `z` and
at most `d` conflicting edges. -/
private theorem log_one_add_discounted_lower (d : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    z - ((d : ℝ) + 1) * z ^ 2 ≤ Real.log (1 + z / (1 + z)^d) := by
  have hp : 0 < 1 + z := by positivity
  have hpow : (0 : ℝ) < (1 + z)^d := pow_pos hp _
  have hone : 1 ≤ (1 + z)^d := one_le_pow₀ (by linarith)
  let y := z / (1 + z)^d
  have hy : 0 ≤ y := div_nonneg hz hpow.le
  have hyz : y ≤ z := (div_le_iff₀ hpow).2 (by nlinarith [mul_nonneg hz (sub_nonneg.mpr hone)])
  have hlog : Real.log (1 + z) ≤ z := by linarith [Real.log_le_sub_one_of_pos hp]
  have hlinear : 1 - (d : ℝ) * z ≤ ((1 + z)^d)⁻¹ := by
    calc
      _ ≤ Real.exp (-(d : ℝ) * z) := by
        simpa [neg_mul, add_comm, sub_eq_add_neg] using Real.add_one_le_exp (-(d : ℝ) * z)
      _ ≤ Real.exp (-Real.log ((1 + z)^d)) := by
        rw [Real.log_pow]
        exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d)])
      _ = _ := by rw [Real.exp_neg, Real.exp_log hpow]
  have hylower : z - (d : ℝ) * z ^ 2 ≤ y := by
    calc
      _ = z * (1 - (d : ℝ) * z) := by ring
      _ ≤ z * ((1 + z)^d)⁻¹ := mul_le_mul_of_nonneg_left hlinear hz
      _ = y := (div_eq_mul_inv _ _).symm
  have hsq : y ^ 2 ≤ z ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hyz) (show 0 ≤ z + y by positivity)]
  exact (show z - ((d : ℝ) + 1) * z ^ 2 ≤ y - y ^ 2 by linarith).trans
    (sub_sq_le_log_one_add hy)


end LogEstimates
