/- GID: D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationParameters
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationParameters
   mirror-E: none(waiver:exact-rational-parameter-inequalities)
   anchors: [mathlib/module/Mathlib.Algebra.Order.GroupWithZero.Basic]
   utility: none
   digest: Positive candidate determinant coefficients on an unrestricted block of indices. -/

import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import OmegaBuild.Commands

/-! Exact parameter inequalities for blocks of arbitrary positive length. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationParameters

/-- The parameters of issue #35404 work for every positive desired block length.
At the least crossing index j, the two exponential contributions remain within the
stated ratio window for the entire next K indices. The determinant bracket is
strictly positive throughout that block. -/
theorem exists_positive_block (K : ℕ) (hK : 0 < K) :
    ∃ j : ℕ, 15 * 5 ^ K < j ∧ j ≤ 2 * (15 * 5 ^ K) ∧
      ∀ h : ℕ, h < K →
        let t : ℚ := 2 ^ (15 * 5 ^ K : ℕ) * (3 / 5) ^ (j + h)
        (3 / 5 : ℚ) ^ K < t ∧ t ≤ 1 ∧
          0 < 4 * ((j + h : ℕ) : ℚ) / 15 * t - (1 + t) ^ 2 := by
  let l : ℕ := 15 * 5 ^ K
  have hl : 0 < l := by dsimp [l]; positivity
  have hex : ∃ n : ℕ, (2 : ℚ) ^ l ≤ (5 / 3 : ℚ) ^ n := by
    refine ⟨2 * l, ?_⟩
    rw [pow_mul (5 / 3 : ℚ) 2 l]
    exact pow_le_pow_left₀ (show (0 : ℚ) ≤ 2 by norm_num)
      (show (2 : ℚ) ≤ (5 / 3 : ℚ) ^ 2 by norm_num) l
  let j := Nat.find hex
  have hj : (2 : ℚ) ^ l ≤ (5 / 3 : ℚ) ^ j := Nat.find_spec hex
  have hjupper : j ≤ 2 * l := Nat.find_min' hex (by
    rw [pow_mul (5 / 3 : ℚ) 2 l]
    exact pow_le_pow_left₀ (show (0 : ℚ) ≤ 2 by norm_num)
      (show (2 : ℚ) ≤ (5 / 3 : ℚ) ^ 2 by norm_num) l)
  have hjlower : l < j := by
    by_contra! h
    have hle := pow_le_pow_right₀ (show (1 : ℚ) ≤ 5 / 3 by norm_num) h
    have hlt := pow_lt_pow_left₀ (show (5 / 3 : ℚ) < 2 by norm_num)
      (by norm_num) (n := l) hl.ne'
    exact (not_lt_of_ge (hj.trans hle)) hlt
  let t (r : ℕ) : ℚ := 2 ^ l * (3 / 5) ^ r
  have htpos (r : ℕ) : 0 < t r := by dsimp [t]; positivity
  have hid (r : ℕ) : (5 / 3 : ℚ) ^ r * (3 / 5 : ℚ) ^ r = 1 := by
    rw [← mul_pow]
    norm_num
  have htj : t j ≤ 1 := by
    dsimp [t]
    rw [← hid j]
    exact mul_le_mul_of_nonneg_right hj (by positivity)
  have hjpos : 0 < j := hl.trans hjlower
  have hjmin : (5 / 3 : ℚ) ^ (j - 1) < (2 : ℚ) ^ l :=
    lt_of_not_ge (Nat.find_min hex (by omega : j - 1 < j))
  have htprev : 1 < t (j - 1) := by
    dsimp [t]
    rw [← hid (j - 1)]
    exact mul_lt_mul_of_pos_right hjmin (by positivity)
  have htadd (r h : ℕ) : t (r + h) = t r * (3 / 5 : ℚ) ^ h := by
    simp [t, pow_add, mul_assoc]
  have htjlower : (3 / 5 : ℚ) < t j := by
    have he : j - 1 + 1 = j := by omega
    rw [← he, htadd, pow_one]
    simpa using mul_lt_mul_of_pos_right htprev (show (0 : ℚ) < 3 / 5 by norm_num)
  refine ⟨j, hjlower, hjupper, ?_⟩
  intro h hh
  change (3 / 5 : ℚ) ^ K < t (j + h) ∧ t (j + h) ≤ 1 ∧
    0 < 4 * ((j + h : ℕ) : ℚ) / 15 * t (j + h) - (1 + t (j + h)) ^ 2
  have htlo : (3 / 5 : ℚ) ^ K < t (j + h) := by
    have hle := pow_le_pow_of_le_one (show (0 : ℚ) ≤ 3 / 5 by norm_num)
      (show (3 / 5 : ℚ) ≤ 1 by norm_num) (show h + 1 ≤ K by omega)
    have hlt := mul_lt_mul_of_pos_right htjlower (show (0 : ℚ) < (3 / 5) ^ h by positivity)
    rw [htadd]
    exact hle.trans_lt (by rw [pow_succ, mul_comm]; exact hlt)
  have hthi : t (j + h) ≤ 1 := by
    rw [htadd]
    have hle := pow_le_pow_of_le_one (show (0 : ℚ) ≤ 3 / 5 by norm_num)
      (show (3 / 5 : ℚ) ≤ 1 by norm_num) (Nat.zero_le h)
    rw [pow_zero] at hle
    calc
      _ ≤ 1 * (3 / 5 : ℚ) ^ h := mul_le_mul_of_nonneg_right htj (by positivity)
      _ ≤ 1 := by simpa using hle
  refine ⟨htlo, hthi, ?_⟩
  have hcast : (15 * 5 ^ K : ℚ) < ((j + h : ℕ) : ℚ) := by
    exact_mod_cast (show 15 * 5 ^ K < j + h by dsimp [l] at hjlower; omega)
  have hp : (1 : ℚ) ≤ 3 ^ K := one_le_pow₀ (by norm_num)
  have hprod : (5 : ℚ) ^ K * (3 / 5 : ℚ) ^ K = 3 ^ K := by
    rw [← mul_pow]
    norm_num
  have htprod : 1 < (5 : ℚ) ^ K * t (j + h) := by
    have hh' := mul_lt_mul_of_pos_left htlo (show 0 < (5 : ℚ) ^ K by positivity)
    rw [hprod] at hh'
    exact hp.trans_lt hh'
  have hr : (5 : ℚ) ^ K < ((j + h : ℕ) : ℚ) / 15 := by linarith
  have hrprod := mul_lt_mul_of_pos_right hr (htpos (j + h))
  have hb : (1 + t (j + h)) ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hthi) (show 0 ≤ 3 + t (j + h) by linarith [htpos (j + h)])]
  nlinarith

#print axioms exists_positive_block

end D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationParameters
