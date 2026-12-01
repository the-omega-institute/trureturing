import D5.S3.Arith.Robin.PriceRecord.FixedBIntegerClock
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exponential sums on the unperturbed exact integer clock. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.FixedBClockSummable

open Real
open D5.S3.Arith.Robin.PriceRecord.FixedBIntegerClock

/-- Every nonnegative integer height has a reference log at least half its binary log height. -/
theorem reference_linear_lower_bound {e : ℤ} (he : 0 ≤ e) :
    (log 2 / 2) * (e : ℝ) ≤ reference e := by
  let R := reference e
  let P := (2 : ℝ) ^ (e + 2 : ℤ)
  let t := targetPrice e
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hlogHalf : (1 / 2 : ℝ) ≤ log 2 :=
    (by norm_num : (1 / 2 : ℝ) ≤ 0.6931471803).trans log_two_gt_d9.le
  have hPow : P = exp (log 2 * ((e : ℝ) + 2)) := by
    unfold P
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast
    rfl
  have hExpTwo : exp (log 2 * 2) = 4 := calc
    _ = exp (log 2 + log 2) := by congr 1; ring
    _ = 4 := by rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hP4 : 4 ≤ P := by
    rw [hPow, ← hExpTwo]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [heR]) hlog.le)
  have hPd : 0 < P - 2 := by linarith only [hP4]
  have hP : 0 < P := by linarith only [hP4]
  have hprice : t ≤ 2 / P := calc
    t ≤ 1 / (P - 2) := by
      change log (1 + 1 / (P - 2)) ≤ 1 / (P - 2)
      have h := log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (P - 2))
      linarith only [h]
    _ ≤ 2 / P := (div_le_div_iff₀ hPd hP).mpr (by linarith only [hP4])
  have ht : 0 < t := targetPrice_pos he
  have hR : 0 < R := reference_pos e
  have hExact := reference_price 1 he
  change price 1 0 R = t at hExact
  simp only [price, zero_mul, sub_zero] at hExact
  have hproduct : log 2 = t * (R * exp R) := by
    rw [← hExact]
    rw [exp_neg]
    field_simp [hR.ne', (exp_pos R).ne']
  have hclock : (log 2 / 2) * P ≤ R * exp R := by
    have h := mul_le_mul_of_nonneg_right hprice
      (mul_nonneg hR.le (exp_pos R).le)
    rw [← hproduct] at h
    have hh : log 2 ≤ 2 * (R * exp R) / P := by
      simpa only [div_mul_eq_mul_div] using h
    have hm := (le_div_iff₀ hP).mp hh
    linarith only [hm]
  have hmain : exp (log 2 * (e : ℝ)) ≤ exp (2 * R) := calc
    _ ≤ (2 * log 2) * exp (log 2 * (e : ℝ)) := by
      exact le_mul_of_one_le_left (exp_pos _).le (by linarith only [hlogHalf])
    _ = (log 2 / 2) * P := by rw [hPow, mul_add, exp_add, hExpTwo]; ring
    _ ≤ R * exp R := hclock
    _ ≤ exp R * exp R :=
      mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp R]) (exp_pos R).le
    _ = _ := by rw [← exp_add]; congr 1; ring
  have hmain' := exp_le_exp.mp hmain
  linarith only [hmain']

/-- The exponential losses at the literal unperturbed integer clock are summable. -/
theorem summable_exp_reference {c : ℝ} (hc : 0 < c) :
    Summable (fun e : ℕ => exp (-c * reference (e : ℤ))) := by
  let q := exp (-(c * (log 2 / 2)))
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hq : q < 1 := exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos hc (div_pos hlog (by norm_num))))
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hsum : Summable (fun e : ℕ => q ^ e) := summable_geometric_of_lt_one hq0 hq
  apply hsum.of_nonneg_of_le (fun e => (exp_pos _).le)
  intro e
  have hheight := reference_linear_lower_bound (e := (e : ℤ)) (by exact_mod_cast Nat.zero_le e)
  have h := mul_le_mul_of_nonpos_left hheight (neg_nonpos.mpr hc.le)
  rw [Int.cast_natCast] at h
  have heq : q ^ e = exp (-c * ((log 2 / 2) * (e : ℝ))) := by
    dsimp only [q]
    rw [← exp_nat_mul]
    congr 1
    ring
  rw [heq]
  exact exp_le_exp.mpr h

end D5.S3.Arith.Robin.PriceRecord.FixedBClockSummable
