/- GID: D5/S1/Recurrence/Algebraic/MatharA025272SixTermRecurrence
   generality: I
   mirror-B: D5/B/S1/Recurrence/Algebraic/MatharA025272SixTermRecurrence
   mirror-E: none(waiver:formal-power-series-proof)
   anchors: []
   utility: none
   digest: Mathar's six-term integer recurrence for the original convolution sequence A025272. -/

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Mathar's recurrence for OEIS A025272

The convolution gives `A² - A = -X + X³ + X⁴` for the integer generating
series `A`. Differentiating and multiplying by `2A - 1` gives the
four-term recurrence listed by Kotešovec. Adding five times its shift
gives Mathar's six-term recurrence.

The source is OEIS A025272, revision 19. The four-term recurrence is
credited there to Václav Kotešovec.
-/

set_option autoImplicit false

namespace D5.S1.Recurrence.Algebraic.MatharA025272SixTermRecurrence

open Finset PowerSeries
open scoped BigOperators PowerSeries

/-- OEIS A025272, extended by zero at index zero. -/
def a025272 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | n + 5 =>
    ∑ i : Fin (n + 4), a025272 (i.val + 1) * a025272 (n + 5 - (i.val + 1))
termination_by n => n
decreasing_by
  all_goals
    have := i.isLt
    omega

private theorem a025272_convolution (n : ℕ) (hn : 5 ≤ n) :
    a025272 n = ∑ i ∈ range (n - 1), a025272 (i + 1) * a025272 (n - (i + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 5 := ⟨n - 5, by omega⟩
  rw [a025272]
  exact Fin.sum_univ_eq_sum_range (fun i => a025272 (i + 1) * a025272 (k + 5 - (i + 1))) _

private theorem coeff_series_sq_succ (a : ℕ → ℤ) (h0 : a 0 = 0) (n : ℕ) :
    coeff (n + 1) ((PowerSeries.mk a) ^ 2) =
      ∑ i ∈ range n, a (i + 1) * a (n + 1 - (i + 1)) := by
  rw [pow_two, coeff_mul]
  simp only [coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp [h0]

private theorem series_quadratic (a : ℕ → ℤ) (h0 : a 0 = 0)
    (h1 : a 1 = 1) (h2 : a 2 = 1) (h3 : a 3 = 1) (h4 : a 4 = 2)
    (hconv : ∀ n, 5 ≤ n → a n = ∑ i ∈ range (n - 1), a (i + 1) * a (n - (i + 1))) :
    (PowerSeries.mk a) ^ 2 - PowerSeries.mk a = -(X : ℤ⟦X⟧) + X ^ 3 + X ^ 4 := by
  ext n
  cases n with
  | zero =>
    simp [pow_two, h0]
  | succ n =>
    simp only [map_sub, coeff_series_sq_succ a h0, coeff_mk, map_add, map_neg,
      coeff_X, coeff_X_pow]
    by_cases hn : 4 ≤ n
    · have he := hconv (n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at he
      rw [← he]
      simp [show n ≠ 0 by omega, show n + 1 ≠ 3 by omega, show n + 1 ≠ 4 by omega]
    · interval_cases n <;> norm_num [Finset.sum_range_succ, h1, h2, h3, h4]

private theorem series_differential (A : ℤ⟦X⟧)
    (h : A ^ 2 - A = -(X : ℤ⟦X⟧) + X ^ 3 + X ^ 4) :
    (1 - 4 * X + 4 * X ^ 3 + 4 * X ^ 4) * (X * derivative A) +
      (2 * X - 6 * X ^ 3 - 8 * X ^ 4) * A = X - 3 * X ^ 3 - 4 * X ^ 4 := by
  have hsq : (2 * A - 1) ^ 2 = 1 - 4 * X + 4 * X ^ 3 + 4 * X ^ 4 := by
    calc
      (2 * A - 1) ^ 2 = 1 + 4 * (A ^ 2 - A) := by ring
      _ = _ := by rw [h]; ring
  have hd : (2 * A - 1) * derivative A = -1 + 3 * X ^ 2 + 4 * X ^ 3 := by
    have h' := congrArg (fun f : ℤ⟦X⟧ => derivative f) h
    simp only [map_sub, map_add, map_neg, derivative_pow, derivative_X, mul_one] at h'
    calc
      (2 * A - 1) * derivative A = derivative (A ^ 2) - derivative A := by
        rw [derivative_pow]
        simp
        ring
      _ = _ := by
        simpa only [derivative_pow, pow_one, Nat.cast_ofNat] using h'
  calc
    _ = X * ((2 * A - 1) * ((2 * A - 1) * derivative A)) +
          (2 * X - 6 * X ^ 3 - 8 * X ^ 4) * A := by rw [← hsq]; ring
    _ = _ := by rw [hd]; ring

private theorem coeff_euler (a : ℕ → ℤ) (n : ℕ) :
    coeff n (X * derivative (PowerSeries.mk a)) = (n : ℤ) * a n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, mul_comm]
    simp

private theorem short_recurrence (a : ℕ → ℤ)
    (h : (PowerSeries.mk a) ^ 2 - PowerSeries.mk a = -(X : ℤ⟦X⟧) + X ^ 3 + X ^ 4)
    (n : ℕ) (hn : 5 ≤ n) :
    (n : ℤ) * a n + (-4 * (n : ℤ) + 6) * a (n - 1) +
      (4 * (n : ℤ) - 18) * a (n - 3) + (4 * (n : ℤ) - 24) * a (n - 4) = 0 := by
  have he := congrArg (coeff n) (series_differential (PowerSeries.mk a) h)
  have hX (f : ℤ⟦X⟧) : coeff n (X * f) = coeff (n - 1) f := by
    rw [← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul', ite_eq_left (by omega)]
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_ofNat_mul] at he
  rw [coeff_euler] at he
  simp only [hX, coeff_X_pow_mul', ite_eq_left (show 3 ≤ n by omega),
    ite_eq_left (show 4 ≤ n by omega), coeff_euler, coeff_mk, coeff_X, coeff_X_pow,
    ite_eq_right (show n ≠ 1 by omega),
    ite_eq_right (show n ≠ 3 by omega), ite_eq_right (show n ≠ 4 by omega),
    mul_zero, sub_zero] at he
  rw [Int.natCast_sub (show 1 ≤ n by omega), Int.natCast_sub (show 3 ≤ n by omega),
    Int.natCast_sub (show 4 ≤ n by omega)] at he
  convert he using 1
  ring

/-- Mathar's integer recurrence holds at every index where all six terms are defined. -/
theorem mathar_recurrence (n : ℕ) (hn : 6 ≤ n) :
    (n : ℤ) * a025272 n + ((n : ℤ) + 1) * a025272 (n - 1) +
      10 * (-2 * (n : ℤ) + 5) * a025272 (n - 2) +
      2 * (2 * (n : ℤ) - 9) * a025272 (n - 3) +
      2 * (12 * (n : ℤ) - 67) * a025272 (n - 4) +
      20 * ((n : ℤ) - 7) * a025272 (n - 5) = 0 := by
  have h := series_quadratic a025272
    (by rw [a025272]) (by rw [a025272]) (by rw [a025272])
    (by rw [a025272]) (by rw [a025272]) a025272_convolution
  have hn' := short_recurrence a025272 h n (by omega)
  have hprev := short_recurrence a025272 h (n - 1) (by omega)
  rw [Int.natCast_sub (show 1 ≤ n by omega), show n - 1 - 1 = n - 2 by omega,
    show n - 1 - 3 = n - 4 by omega, show n - 1 - 4 = n - 5 by omega] at hprev
  convert congrArg₂ (fun x y : ℤ => x + 5 * y) hn' hprev using 1 <;> ring

end D5.S1.Recurrence.Algebraic.MatharA025272SixTermRecurrence
