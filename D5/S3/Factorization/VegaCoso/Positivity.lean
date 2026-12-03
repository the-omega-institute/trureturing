/- GID: D5/S3/Factorization/VegaCoso/Positivity
   generality: G
   mirror-B: D5/B/S3/Factorization/VegaCoso/Positivity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the coefficient absorption exponent by a binomial comparison. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

namespace VegaCoso

open Polynomial

noncomputable section

def Nonneg (p : ℤ[X]) : Prop := ∀ j, 0 ≤ p.coeff j

def leftLinear (n : ℕ) : ℤ[X] := X + C (n : ℤ)

def rightLinear (n : ℕ) : ℤ[X] := C (n : ℤ) * X + 1

def quadratic : ℤ[X] := X ^ 2 - X + 1

def base (n : ℕ) : ℤ[X] := leftLinear n * rightLinear n

theorem base_eq (n : ℕ) :
    base n = C (n : ℤ) * X ^ 2 + C ((n : ℤ)^2 + 1) * X + C (n : ℤ) := by
  simp only [base, leftLinear, rightLinear, map_add, map_pow, map_one]
  ring

theorem Nonneg.mul {p q : ℤ[X]} (hp : Nonneg p) (hq : Nonneg q) : Nonneg (p * q) :=
  fun j => by
    rw [coeff_mul]
    exact Finset.sum_nonneg fun pair _ => mul_nonneg (hp pair.1) (hq pair.2)

theorem Nonneg.pow {p : ℤ[X]} (hp : Nonneg p) (k : ℕ) : Nonneg (p ^ k) := by
  induction k with
  | zero => intro j; cases j <;> simp [coeff_one]
  | succ k ih => rw [pow_succ]; exact ih.mul hp

private theorem leftLinear_pow_nonneg (n k : ℕ) : Nonneg (leftLinear n ^ k) := by
  intro j
  rw [leftLinear, coeff_X_add_C_pow]
  exact mul_nonneg (pow_nonneg (Int.natCast_nonneg n) _) (Int.natCast_nonneg _)

private theorem rightLinear_nonneg (n : ℕ) : Nonneg (rightLinear n) := by
  intro j
  cases j with
  | zero => simp [rightLinear]
  | succ j =>
    rw [rightLinear, coeff_add, coeff_C_mul, coeff_one, ite_eq_right (Nat.succ_ne_zero j), add_zero]
    rw [coeff_X]
    split <;> simp

theorem base_nonneg (n : ℕ) : Nonneg (base n) := by
  simpa [base] using (leftLinear_pow_nonneg n 1).mul (rightLinear_nonneg n)

private theorem leftLinear_pow_coeff_succ_le (n j : ℕ) :
    (leftLinear n ^ n).coeff (j + 1) ≤ (leftLinear n ^ n).coeff j := by
  simp only [leftLinear, coeff_X_add_C_pow]
  exact_mod_cast (show n ^ (n - (j + 1)) * n.choose (j + 1) ≤
      n ^ (n - j) * n.choose j from by
    by_cases hj : j < n
    · have hsub : n - j = n - (j + 1) + 1 := by omega
      have hchoose : n.choose (j + 1) ≤ n * n.choose j := calc
        n.choose (j + 1) ≤ n.choose (j + 1) * (j + 1) := by
          simpa using Nat.mul_le_mul_left (n.choose (j + 1)) (show 1 ≤ j + 1 by omega)
        _ = n.choose j * (n - j) := Nat.choose_succ_right_eq n j
        _ ≤ n.choose j * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = n * n.choose j := Nat.mul_comm _ _
      rw [hsub, pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ hchoose
    · rw [Nat.choose_eq_zero_of_lt (show n < j + 1 by omega), mul_zero]
      exact Nat.zero_le _)

private theorem leftLinear_pow_mul_quadratic_nonneg (n : ℕ) (hn : 0 < n) :
    Nonneg (leftLinear n ^ n * quadratic) := by
  let p := leftLinear n ^ n
  change Nonneg (p * quadratic)
  have hp : Nonneg p := leftLinear_pow_nonneg n n
  intro j
  rw [quadratic, mul_add, mul_sub, mul_one, coeff_add, coeff_sub]
  rcases j with _ | _ | j
  · rw [coeff_mul_X_pow', coeff_mul_X_zero, ite_eq_right (by omega), zero_sub, neg_zero, zero_add]
    exact hp 0
  · rw [coeff_mul_X_pow', coeff_mul_X, ite_eq_right (by omega), zero_sub]
    have heq : p.coeff 1 = p.coeff 0 := by
      simp only [p, leftLinear, coeff_X_add_C_pow, Nat.choose_one_right, Nat.choose_zero_right,
        Nat.cast_one, mul_one, Nat.sub_zero]
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    rw [heq, neg_add_cancel]
  · rw [coeff_mul_X_pow, coeff_mul_X]
    exact add_nonneg (sub_nonneg.mpr (leftLinear_pow_coeff_succ_le n j)) (hp (j + 2))

/-- Every coefficient of the shifted numerator of the Laurent product at k = n is nonnegative. -/
theorem nonneg_at_n (n : ℕ) (hn : 0 < n) : Nonneg (base n ^ n * quadratic) := by
  rw [base, mul_pow, mul_right_comm]
  exact (leftLinear_pow_mul_quadratic_nonneg n hn).mul ((rightLinear_nonneg n).pow n)

end
end VegaCoso
