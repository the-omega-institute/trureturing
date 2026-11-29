/- GID: D5/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease
   generality: I
   mirror-B: D5/B/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Inverse]
   utility: none
   digest: Kimberling's A289262 reciprocal floor-series coefficients increase strictly. -/

import Mathlib.Data.Rat.Floor
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import OmegaBuild.Commands

/-! The strict-increase conjecture in OEIS A289262, revision 23. -/

compile_only_with_mathlib

namespace D5.S1.Recurrence.Algebraic.FloorSeries.KimberlingA289262StrictIncrease

open PowerSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

/-- The denominator of the original reciprocal series, with its first coefficient at zero. -/
def floorSeries : PowerSeries ℤ :=
  mk (fun n => (-1) ^ n * ⌊(11 : ℚ) * ((n : ℚ) + 1) / 7⌋)

/-- The unique inverse has strictly increasing adjacent coefficients from index zero. -/
def claim : Prop :=
  (∃! A : PowerSeries ℤ, A * floorSeries = 1) ∧
    ∀ A : PowerSeries ℤ, A * floorSeries = 1 → ∀ n : ℕ, coeff n A < coeff (n + 1) A

private def floorValue (n : ℕ) : ℤ :=
  ⌊(11 : ℚ) * ((n : ℚ) + 1) / 7⌋

private theorem floorValue_add_seven (n : ℕ) : floorValue (n + 7) = floorValue n + 11 := by
  unfold floorValue
  rw [show (11 : ℚ) * (((n + 7 : ℕ) : ℚ) + 1) / 7 =
      11 * ((n : ℚ) + 1) / 7 + ((11 : ℤ) : ℚ) by push_cast; ring]
  exact Int.floor_add_intCast _ _

private def alternating : PowerSeries ℤ := mk (fun n => (-1) ^ n)

private def initialPolynomial : PowerSeries ℤ :=
  1 - 3 * X ^ 1 + 4 * X ^ 2 - 6 * X ^ 3 + 7 * X ^ 4 -
    9 * X ^ 5 + 11 * X ^ 6

private theorem floor_shift :
    floorSeries + (floorSeries + 11 * alternating) * X ^ 7 = initialPolynomial := by
  ext n
  simp only [map_add, map_sub, floorSeries, alternating, initialPolynomial, coeff_mul_X_pow',
    coeff_mk, coeff_ofNat_mul, coeff_one, coeff_X_pow]
  change (-1 : ℤ) ^ n * floorValue n +
    (if 7 ≤ n then (-1 : ℤ) ^ (n - 7) * floorValue (n - 7) +
      11 * (-1 : ℤ) ^ (n - 7) else 0) = _
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> norm_num [floorValue]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    have hz (i : ℕ) (hi : i ≤ 6) : k + 7 ≠ i := by omega
    simp only [show 7 ≤ k + 7 by omega, ite_true, Nat.add_sub_cancel, floorValue_add_seven,
      pow_add, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide),
      hz 4 (by decide), hz 5 (by decide), hz 6 (by decide), ite_false]
    ring

private def clearedDenominator : PowerSeries ℤ :=
  1 - 2 * X ^ 1 + X ^ 2 - 2 * X ^ 3 + X ^ 4 - 2 * X ^ 5 + 2 * X ^ 6

private theorem cleared_floor :
    (1 + X) * (1 + X ^ 7) * floorSeries = clearedDenominator := by
  have geo : alternating * (1 + X) = 1 := mk_neg_one_pow_mul_one_add_eq_one ℤ
  have shift := floor_shift
  unfold initialPolynomial at shift
  unfold clearedDenominator
  linear_combination (1 + X) * shift - 11 * X ^ 7 * geo

private theorem cleared_reciprocal {A : PowerSeries ℤ} (hA : A * floorSeries = 1) :
    A * clearedDenominator = 1 + X ^ 1 + X ^ 7 + X ^ 8 := by
  rw [← cleared_floor]
  linear_combination ((1 + X) * (1 + X ^ 7)) * hA

private theorem coefficient_equation {A : PowerSeries ℤ} (hA : A * floorSeries = 1) (n : ℕ) :
    let a := fun i => coeff i A
    let lag := fun k => if k ≤ n then a (n - k) else 0
    a n - 2 * lag 1 + lag 2 - 2 * lag 3 + lag 4 - 2 * lag 5 + 2 * lag 6 =
      (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) +
        (if n = 7 then 1 else 0) + (if n = 8 then 1 else 0) := by
  have h := congrArg (fun F => coeff n F) (cleared_reciprocal hA)
  simpa only [clearedDenominator, mul_add, mul_sub, mul_one, mul_left_comm A (2 : PowerSeries ℤ),
    map_add, map_sub, coeff_mul_X_pow', coeff_ofNat_mul, coeff_one, coeff_X_pow] using h

private theorem coefficients_increase {A : PowerSeries ℤ} (hA : A * floorSeries = 1) :
    ∀ n : ℕ, 0 < coeff n A ∧ coeff n A < coeff (n + 1) A := by
  have equation := coefficient_equation hA
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 8 with hn | hn
    · have e0 := equation 0
      have e1 := equation 1
      have e2 := equation 2
      have e3 := equation 3
      have e4 := equation 4
      have e5 := equation 5
      have e6 := equation 6
      have e7 := equation 7
      have e8 := equation 8
      norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8
      simp only [← coeff_zero_eq_constantCoeff_apply] at e0 e1 e2 e3 e4 e5 e6
      interval_cases n <;> constructor <;> norm_num <;>
        (try simp only [← coeff_zero_eq_constantCoeff_apply]) <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
      have h := equation (k + 9)
      have lag_le (i : ℕ) (hi : i ≤ 6) : i ≤ k + 9 := by omega
      have index_ne (i : ℕ) (hi : i ≤ 8) : k + 9 ≠ i := by omega
      simp only [lag_le 1 (by decide), lag_le 2 (by decide), lag_le 3 (by decide),
        lag_le 4 (by decide), lag_le 5 (by decide), lag_le 6 (by decide),
        index_ne 0 (by decide), index_ne 1 (by decide),
        index_ne 7 (by decide), index_ne 8 (by decide), ite_true, ite_false,
        zero_add, show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega,
        show k + 9 - 3 = k + 6 by omega, show k + 9 - 4 = k + 5 by omega,
        show k + 9 - 5 = k + 4 by omega, show k + 9 - 6 = k + 3 by omega] at h
      have delta : coeff (k + 9) A - coeff (k + 8) A =
          (coeff (k + 8) A - coeff (k + 7) A) + coeff (k + 6) A +
            (coeff (k + 6) A - coeff (k + 5) A) +
            2 * (coeff (k + 4) A - coeff (k + 3) A) := by omega
      clear h
      have h7 := ih (k + 7) (by omega)
      have h6 := ih (k + 6) (by omega)
      have h5 := ih (k + 5) (by omega)
      have h3 := ih (k + 3) (by omega)
      change 0 < coeff (k + 8) A ∧ coeff (k + 8) A < coeff (k + 9) A
      change _ ∧ coeff (k + 7) A < coeff (k + 8) A at h7
      change _ ∧ coeff (k + 5) A < coeff (k + 6) A at h5
      change _ ∧ coeff (k + 3) A < coeff (k + 4) A at h3
      exact ⟨by omega, by omega⟩

/-- Kimberling's A289262 conjecture for the inverse of the original formal floor series. -/
theorem result : claim := by
  let A := invOfUnit floorSeries 1
  have hA : A * floorSeries = 1 :=
    invOfUnit_mul _ _ (by norm_num [floorSeries, constantCoeff_mk])
  refine ⟨⟨A, hA, fun B hB => ?_⟩, fun B hB n => (coefficients_increase hB n).2⟩
  calc
    B = B * (A * floorSeries) := by rw [hA, mul_one]
    _ = A * (B * floorSeries) := mul_left_comm _ _ _
    _ = A := by rw [hB, mul_one]

end

end D5.S1.Recurrence.Algebraic.FloorSeries.KimberlingA289262StrictIncrease
