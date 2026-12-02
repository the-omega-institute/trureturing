/- GID: D5/S3/Factorization/VegaCoso/Threshold
   generality: G
   mirror-B: D5/B/S3/Factorization/VegaCoso/Threshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A central coefficient recurrence bounds the first feasible correction exponent. -/

import D5.S3.Factorization.VegaCoso.Positivity
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Linarith

namespace VegaCoso

open Polynomial

private theorem base_natDegree_le (n : ℕ) : (base n).natDegree ≤ 2 := by
  rw [natDegree_le_iff_coeff_eq_zero, base_eq]
  intro j hj
  have h1 : j ≠ 1 := by omega
  have h2 : j ≠ 2 := by omega
  have h0 : j ≠ 0 := by omega
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, ite_eq_right h0,
    ite_eq_right h1.symm, ite_eq_right h2, mul_zero, add_zero]

private theorem base_pow_reflect (n k : ℕ) : (base n ^ k).reflect (k * 2) = base n ^ k := by
  have hb : (base n).reflect 2 = base n := by
    rw [base_eq]
    conv_lhs =>
      rw [reflect_add, reflect_add, reflect_C_mul_X_pow, ← pow_one (X : ℤ[X]),
        reflect_C_mul_X_pow, reflect_C]
    simp [pow_one, add_comm, add_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ,
      reflect_mul _ _ (natDegree_pow_le_of_le k (base_natDegree_le n)) (base_natDegree_le n),
      ih, hb]

private theorem base_pow_center_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < (base n ^ k).coeff k := by
  have ha : 0 < (n : ℤ)^2 + 1 := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    let p := base n ^ k
    have hp : Nonneg p := (base_nonneg n).pow k
    change 0 < (p * base n).coeff (k + 1)
    rw [base_eq, mul_add, mul_add, coeff_add, coeff_add, mul_left_comm p (C (n : ℤ)),
      coeff_C_mul, mul_left_comm p (C ((n : ℤ)^2 + 1)), coeff_C_mul, coeff_mul_X, coeff_mul_C]
    have hshift : 0 ≤ (p * X ^ 2).coeff (k + 1) := by
      rw [coeff_mul_X_pow']
      split
      · exact hp _
      · exact le_rfl
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg (Int.natCast_nonneg _) hshift) (mul_pos ha ih))
      (mul_nonneg (hp _) (Int.natCast_nonneg _))

/-- The coefficient relation obtained from the logarithmic derivative identity, without division. -/
theorem center_recurrence (n k : ℕ) :
    ((n : ℤ)^2 + 1) * (base n ^ k).coeff (k + 1) +
       (n : ℤ) * (k + 2 : ℤ) * (base n ^ k).coeff (k + 2) =
       (n : ℤ) * (k : ℤ) * (base n ^ k).coeff k := by
  cases k with
  | zero =>
    simp [coeff_one]
  | succ j =>
    let f := base n
    let g := f ^ (j + 1)
    change ((n : ℤ)^2 + 1) * g.coeff (j + 1 + 1) +
       (n : ℤ) * ((j : ℤ) + 1 + 2) * g.coeff (j + 1 + 2) =
       (n : ℤ) * ((j : ℤ) + 1) * g.coeff (j + 1)
    have hd : f * g.derivative = C (j + 1 : ℤ) * (f.derivative * g) := by
      dsimp only [g]
      rw [derivative_pow_succ, pow_succ]
      ring
    have hf' : f.derivative = C (2 * (n : ℤ)) * X + C ((n : ℤ)^2 + 1) := by
      simp [f, base_eq, derivative_add, derivative_mul, derivative_sq]
      ring
    have hc := congrArg (fun p : ℤ[X] => p.coeff (j + 1 + 1)) hd
    change (f * g.derivative).coeff (j + 1 + 1) = _ at hc
    rw [hf'] at hc
    conv at hc =>
      lhs
      rw [show f = _ from base_eq n, add_mul, add_mul, mul_assoc, mul_assoc]
    conv at hc =>
      rhs
      rw [add_mul, mul_assoc]
    simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul,
      coeff_derivative, Nat.cast_add, Nat.cast_one] at hc
    linarith only [hc]

/-- The central coefficient obstruction, with its integral remainder of one. -/
theorem obstruction {n k : ℕ} (hn : 0 < n) (hk : Nonneg (base n ^ k * quadratic)) :
    n^2 + 1 ≤ 2 * n * k := by
  cases k with
  | zero =>
    have hn1 := hk 1
    simp [quadratic, coeff_sub, coeff_X_pow, coeff_one] at hn1
  | succ j =>
    let k := j + 1
    let g := base n ^ k
    have hs : g.coeff j = g.coeff (k + 1) := by
      have hr := congrArg (fun p : ℤ[X] => p.coeff j) (base_pow_reflect n k)
      simpa [g, coeff_reflect, revAt_le (show j ≤ k * 2 by dsimp [k]; omega),
        show k * 2 - j = k + 1 by dsimp [k]; omega] using hr.symm
    have hh : g.coeff k ≤ 2 * g.coeff (k + 1) := by
      have h := hk (k + 1)
      change 0 ≤ (g * quadratic).coeff (k + 1) at h
      rw [quadratic, mul_add, mul_sub, mul_one, coeff_add, coeff_sub, coeff_mul_X,
        show k + 1 = j + 2 by rfl, coeff_mul_X_pow, hs] at h
      change 0 ≤ g.coeff (k + 1) - g.coeff k + g.coeff (k + 1) at h
      linarith only [h]
    have h2 : 0 ≤ (n : ℤ) * (k + 2 : ℤ) * g.coeff (k + 2) :=
      mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (by positivity)) ((base_nonneg n).pow k _)
    have he := center_recurrence n k
    have ha : 0 ≤ (n : ℤ)^2 + 1 := by positivity
    have hprod : ((n : ℤ)^2 + 1) * g.coeff k ≤ (2 * (n : ℤ) * k) * g.coeff k := calc
      _ ≤ ((n : ℤ)^2 + 1) * (2 * g.coeff (k + 1)) := mul_le_mul_of_nonneg_left hh ha
      _ ≤ _ := by
        change _ = _ at he
        linarith only [he, h2]
    have hout := le_of_mul_le_mul_right hprod (base_pow_center_pos hn k)
    exact_mod_cast hout

/-- Least exponent for which the shifted numerator has all coefficients nonnegative. -/
noncomputable def leastExponent (n : ℕ) (hn : 0 < n) : ℕ := by
  classical
  exact Nat.find (⟨n, nonneg_at_n n hn⟩ : ∃ k, Nonneg (base n ^ k * quadratic))

theorem leastExponent_spec (n : ℕ) (hn : 0 < n) :
    Nonneg (base n ^ leastExponent n hn * quadratic) := by
  classical
  exact Nat.find_spec (⟨n, nonneg_at_n n hn⟩ : ∃ k, Nonneg (base n ^ k * quadratic))

theorem leastExponent_min {n k : ℕ} (hn : 0 < n) (hk : Nonneg (base n ^ k * quadratic)) :
    leastExponent n hn ≤ k := by
  classical
  exact Nat.find_min' (⟨n, nonneg_at_n n hn⟩ : ∃ l, Nonneg (base n ^ l * quadratic)) hk

theorem leastExponent_bounds {n : ℕ} (hn : 2 ≤ n) :
    n / 2 + 1 ≤ leastExponent n (by omega) ∧ leastExponent n (by omega) ≤ n := by
  have hn' : 0 < n := by omega
  let k := leastExponent n hn'
  change n / 2 + 1 ≤ k ∧ k ≤ n
  refine ⟨?_, leastExponent_min hn' (nonneg_at_n n hn')⟩
  have h : n^2 + 1 ≤ 2 * n * k := obstruction hn' (leastExponent_spec n hn')
  by_contra! hlt
  have hsmall : 2 * k ≤ n := by omega
  have hlarge : 2 * n * k ≤ n ^ 2 := by
    calc
      2 * n * k = n * (2 * k) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n hsmall
      _ = n ^ 2 := by ring
  omega

end VegaCoso
