/- GID: D5/S3/Analytic/ShiftedJacobi
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedJacobi
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: [mathlib/module/Mathlib.RingTheory.Polynomial.ShiftedLegendre]
   utility: none
   digest: The shifted Jacobi polynomial with weight X^a satisfies a polynomial Rodrigues identity and exact endpoint formulas. -/

import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-! # Shifted Jacobi polynomials with one integral weight parameter -/

namespace D5.S3.Analytic.ShiftedJacobi

open Polynomial Finset

/-- The integral polynomial for `P_ell^(a,0)(1-2q)`. With `a = 0`, this
is definitionally Mathlib's `Polynomial.shiftedLegendre`. -/
noncomputable def shiftedJacobi (ell a : ℕ) : ℤ[X] :=
  ∑ i ∈ range (ell + 1), C ((-1 : ℤ) ^ i * ell.choose i * (ell + a + i).choose ell) * X ^ i

/-- The monomial coefficient, including indices beyond the degree. -/
theorem coeff_shiftedJacobi (ell a i : ℕ) :
    (shiftedJacobi ell a).coeff i = (-1 : ℤ) ^ i * ell.choose i * (ell + a + i).choose ell := by
  rw [shiftedJacobi, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  simp +contextual [Nat.choose_eq_zero_of_lt]

private lemma coeff_one_sub_X_pow (ell i : ℕ) :
    ((1 - X : ℤ[X]) ^ ell).coeff i = (-1 : ℤ) ^ i * ell.choose i := by
  rw [show (1 - X : ℤ[X]) = C (-1) * X + 1 by simp [sub_eq_add_neg, add_comm],
    add_pow, finsetSum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← C_eq_natCast, coeff_mul_C, ← C_pow,
    coeff_C_mul_X_pow]
  simp +contextual [Nat.choose_eq_zero_of_lt]

/-- Rodrigues' formula with the factor `X^a` cleared, valid as a
polynomial identity and hence also at the endpoints. -/
theorem shiftedJacobi_rodrigues (ell a : ℕ) :
    (derivative^[ell]) (X ^ (ell + a) * (1 - X : ℤ[X]) ^ ell) =
      (ell.factorial : ℤ[X]) * (X ^ a * shiftedJacobi ell a) := by
  ext i
  rw [coeff_iterate_derivative, ← C_eq_natCast, coeff_C_mul,
    coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hi : a ≤ i
  · rw [ite_eq_left hi, ite_eq_left (by omega : ell + a ≤ i + ell),
      show i + ell - (ell + a) = i - a by omega,
      coeff_one_sub_X_pow, coeff_shiftedJacobi, Nat.descFactorial_eq_factorial_mul_choose,
      show ell + a + (i - a) = i + ell by omega]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    ring
  · rw [ite_eq_right hi, ite_eq_right (by omega : ¬ ell + a ≤ i + ell), smul_zero, mul_zero]

/-- The normalization at the endpoint opposite `q = 0`. -/
theorem shiftedJacobi_eval_one (ell a : ℕ) :
    (shiftedJacobi ell a).eval 1 = (-1 : ℤ) ^ ell := by
  let p : ℤ[X] := X ^ (ell + a) * (1 - X) ^ ell
  have hp : p.comp (1 - X) = X ^ ell * (1 - X) ^ (ell + a) := by
    simp [p, mul_comp, pow_comp, sub_comp, mul_comm]
  have hc : (derivative^[ell] (p.comp (1 - X))).eval 0 = (ell.factorial : ℤ) := by
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, hp,
      coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
    simp [Nat.descFactorial_self]
  rw [iterate_derivative_comp_one_sub_X] at hc
  have hr : derivative^[ell] p = (ell.factorial : ℤ[X]) * (X ^ a * shiftedJacobi ell a) :=
    shiftedJacobi_rodrigues ell a
  rw [hr] at hc
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_comp, eval_sub, eval_X,
    sub_zero, eval_natCast, one_pow, one_mul] at hc
  have hs : (-1 : ℤ) ^ ell * (-1) ^ ell = 1 := by rw [← mul_pow]; simp
  apply mul_left_cancel₀ (show (ell.factorial : ℤ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero ell)
  calc
    (ell.factorial : ℤ) * (shiftedJacobi ell a).eval 1 =
        (-1 : ℤ) ^ ell * ((-1) ^ ell * ((ell.factorial : ℤ) * (shiftedJacobi ell a).eval 1)) := by
      rw [← mul_assoc, hs, one_mul]
    _ = (ell.factorial : ℤ) * (-1) ^ ell := by rw [hc, mul_comm]

end D5.S3.Analytic.ShiftedJacobi
