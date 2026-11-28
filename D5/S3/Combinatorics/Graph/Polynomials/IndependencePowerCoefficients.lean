/- GID: D5/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/IndependencePowerCoefficients
   mirror-E: none(waiver:exact-rational-coefficient-identity)
   anchors: [mathlib/module/Mathlib.RingTheory.Polynomial.Pochhammer]
   utility: none
   digest: Power coefficients are polynomials in the exponent with exact highest coefficients. -/

import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

/-! Fixed-degree coefficients as exact polynomials in a natural exponent. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Graph.Polynomials.IndependencePowerCoefficients

open Polynomial Finset
open scoped BigOperators

/-- The coefficient of degree `r` in `H * (1 + X * Q)^m`, interpolated by
falling factorials in the exponent variable `m`. -/
def exponentPolynomial (H Q : ℚ[X]) (r : ℕ) : ℚ[X] :=
  ∑ q ∈ range (r + 1), C ((H * Q ^ q).coeff (r - q) / (q.factorial : ℚ)) *
    descPochhammer ℚ q

/-- The interpolation agrees at every natural exponent, including exponents
smaller than the requested coefficient index. -/
theorem eval_exponentPolynomial (H Q : ℚ[X]) (r m : ℕ) :
    (exponentPolynomial H Q r).eval (m : ℚ) = (H * (1 + X * Q) ^ m).coeff r := by
  classical
  let term (q : ℕ) : ℚ := (H * Q ^ q).coeff (r - q) * (m.choose q : ℚ)
  have hexpand : (H * (1 + X * Q) ^ m).coeff r =
      ∑ q ∈ range (m + 1), if q ≤ r then term q else 0 := by
    rw [add_comm (1 : ℚ[X]), add_pow, Finset.mul_sum, finsetSum_coeff]
    apply sum_congr rfl
    intro q _
    rw [one_pow, mul_one, mul_pow]
    have h : H * (X ^ q * Q ^ q * (m.choose q : ℚ[X])) =
        X ^ q * ((H * Q ^ q) * C (m.choose q : ℚ)) := by
      rw [C_eq_natCast]
      ring
    rw [h, coeff_X_pow_mul']
    split_ifs <;> simp [term]
  have heval : (exponentPolynomial H Q r).eval (m : ℚ) =
      ∑ q ∈ range (r + 1), term q := by
    unfold exponentPolynomial
    rw [eval_finsetSum]
    apply sum_congr rfl
    intro q _
    rw [eval_mul, eval_C]
    dsimp [term]
    rw [Nat.cast_choose_eq_descPochhammer_div]
    ring
  rw [heval, hexpand]
  by_cases hrm : r ≤ m
  · rw [← sum_subset (range_mono (Nat.succ_le_succ hrm))
      (fun q _ hq => ite_eq_right (by simpa [mem_range] using hq : ¬ q ≤ r))]
    apply sum_congr rfl
    intro q hq
    rw [ite_eq_left (by simpa [mem_range] using hq : q ≤ r)]
  · have hmr : m ≤ r := by omega
    rw [← sum_subset (range_mono (Nat.succ_le_succ hmr)) (f := term)]
    · apply sum_congr rfl
      intro q hq
      rw [ite_eq_left (by have := mem_range.mp hq; omega : q ≤ r)]
    · intro q _ hq
      have hmq : m < q := by simpa [mem_range] using hq
      simp [term, Nat.choose_eq_zero_of_lt hmq]

/-- The degree bound holds even when the highest coefficient vanishes. -/
theorem natDegree_exponentPolynomial_le (H Q : ℚ[X]) (r : ℕ) :
    (exponentPolynomial H Q r).natDegree ≤ r := by
  unfold exponentPolynomial
  apply natDegree_sum_le_of_forall_le _
  intro q hq
  exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.lt_succ_iff.mp (mem_range.mp hq))

/-- The coefficient at the degree bound is determined only by the constant
coefficients of H and Q. No positivity assumption is needed. -/
theorem coeff_exponentPolynomial_top (H Q : ℚ[X]) (r : ℕ) :
    (exponentPolynomial H Q r).coeff r = H.coeff 0 * (Q.coeff 0) ^ r / (r.factorial : ℚ) := by
  unfold exponentPolynomial
  rw [sum_range_succ, coeff_add, finsetSum_coeff]
  have hz : (∑ q ∈ range r,
      (C ((H * Q ^ q).coeff (r - q) / (q.factorial : ℚ)) * descPochhammer ℚ q).coeff r) = 0 := by
    apply sum_eq_zero
    intro q hq
    have hzq : (descPochhammer ℚ q).coeff r = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simpa using mem_range.mp hq)
    rw [coeff_C_mul, hzq, mul_zero]
  rw [hz, zero_add, coeff_C_mul, Nat.sub_self]
  have hm : (descPochhammer ℚ r).coeff r = 1 := by
    simpa only [descPochhammer_natDegree] using (monic_descPochhammer ℚ r).coeff_natDegree
  rw [hm, mul_one]
  change (constantCoeff (H * Q ^ r)) / _ = constantCoeff H * (constantCoeff Q) ^ r / _
  rw [map_mul, map_pow]

#print axioms eval_exponentPolynomial
#print axioms natDegree_exponentPolynomial_le
#print axioms coeff_exponentPolynomial_top

end D5.S3.Combinatorics.Graph.Polynomials.IndependencePowerCoefficients
