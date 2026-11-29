/- GID: D5/S3/Observer/Hilbert/MobiusJordanCoercivity
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/MobiusJordanCoercivity
   mirror-E: none(waiver:universal-arithmetic-inequality)
   anchors: []
   utility: none
   digest: Jordan weights control finite complex multiples inversion with constant five halves. -/

import D5.S3.Observer.Hilbert.MobiusMultiplesCoercivity
import D5.S3.Factorization.JordanCototientRecordLimitInfinity
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp

/-! The exact Möbius squarefree weights are bounded by Jordan weights. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.MobiusJordanCoercivity

open Finset
open scoped BigOperators
open D5.S3.Observer.Hilbert.MobiusMultiplesCoercivity
open D5.S3.Factorization.JordanCototientRecordLimitInfinity

private theorem moebius_norm_sq (n : ℕ) :
    ‖(ArithmeticFunction.moebius n : ℂ)‖ ^ 2 = if Squarefree n then 1 else 0 := by
  rw [Complex.norm_intCast, sq_abs, ← Int.cast_pow, ArithmeticFunction.moebius_sq]
  split_ifs <;> norm_num

private theorem squarefree_divisor_product (n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, (if Squarefree d then (1 : ℝ) else 0) / (d : ℝ) ^ 2) =
      ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ) ^ 2) := by
  calc
    _ = ∑ d ∈ n.divisors with Squarefree d, (1 : ℝ) / (d : ℝ) ^ 2 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      split_ifs <;> simp_all
    _ = ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Nat.sum_divisors_filter_squarefree hn]
      simp only [Nat.factors_eq]
      apply sum_congr rfl
      intro s _
      rw [s.prod_val, Function.id_def]
      simp only [Nat.cast_prod, one_div, prod_pow, prod_inv_distrib]
    _ = _ := (prod_one_add _).symm

private theorem mobius_weight_product (n : ℕ) :
    mobiusDivisorWeight n =
      (n : ℝ) ^ 2 * ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ) ^ 2) := by
  by_cases hn : n = 0
  · simp [hn, mobiusDivisorWeight]
  rw [mobiusDivisorWeight,
    ← Nat.sum_divisorsAntidiagonal (fun x y =>
      (x : ℝ) ^ 2 * ‖(ArithmeticFunction.moebius y : ℂ)‖ ^ 2),
    Nat.sum_divisorsAntidiagonal' (fun x y =>
      (x : ℝ) ^ 2 * ‖(ArithmeticFunction.moebius y : ℂ)‖ ^ 2)]
  calc
    _ = (n : ℝ) ^ 2 *
        ∑ d ∈ n.divisors, (if Squarefree d then (1 : ℝ) else 0) / (d : ℝ) ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd), div_pow, moebius_norm_sq]
      ring
    _ = _ := by rw [squarefree_divisor_product n hn]

private def inversePower (k : ℕ) (hk : 0 < k) : ℕ →*₀ ℝ where
  toFun n := 1 / (n : ℝ) ^ k
  map_zero' := by simp [hk.ne']
  map_one' := by simp
  map_mul' m n := by simp [Nat.cast_mul, mul_pow, one_div, mul_inv_rev, mul_comm]

private theorem inversePower_apply (k : ℕ) (hk : 0 < k) (n : ℕ) :
    inversePower k hk n = 1 / (n : ℝ) ^ k := rfl

private theorem prime_ratio_product :
    HasProd (fun p : Nat.Primes =>
      (1 + 1 / (p : ℝ) ^ 2) / (1 - 1 / (p : ℝ) ^ 2)) (5 / 2 : ℝ) := by
  have hs2 : Summable (fun n : ℕ => ‖inversePower 2 (by norm_num) n‖) := by
    simpa only [inversePower_apply, norm_div, norm_one, norm_pow, Real.norm_natCast] using
      hasSum_zeta_two.summable
  have hs4 : Summable (fun n : ℕ => ‖inversePower 4 (by norm_num) n‖) := by
    simpa only [inversePower_apply, norm_div, norm_one, norm_pow, Real.norm_natCast] using
      hasSum_zeta_four.summable
  have h2 : HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ) ^ 2)⁻¹)
      (Real.pi ^ 2 / 6) := by
    have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd
      (f := inversePower 2 (by norm_num)) hs2
    change HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ) ^ 2)⁻¹)
      (∑' n : ℕ, 1 / (n : ℝ) ^ 2) at h
    rw [hasSum_zeta_two.tsum_eq] at h
    exact h
  have h4 : HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ) ^ 4)⁻¹)
      (Real.pi ^ 4 / 90) := by
    have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd
      (f := inversePower 4 (by norm_num)) hs4
    change HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ) ^ 4)⁻¹)
      (∑' n : ℕ, 1 / (n : ℝ) ^ 4) at h
    rw [hasSum_zeta_four.tsum_eq] at h
    exact h
  have h := (h2.mul h2).div₀ h4 (by positivity)
  convert h using 1
  · funext p
    have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp2 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    have hp4 : (1 : ℝ) < (p : ℝ) ^ 4 := by nlinarith [sq_nonneg ((p : ℝ) ^ 2 - 1)]
    have h2n : 1 - 1 / (p : ℝ) ^ 2 ≠ 0 :=
      (sub_pos.mpr ((div_lt_one (by positivity)).mpr hp2)).ne'
    have h4n : 1 - 1 / (p : ℝ) ^ 4 ≠ 0 :=
      (sub_pos.mpr ((div_lt_one (by positivity)).mpr hp4)).ne'
    field_simp [hp0, h2n, h4n]
    <;> ring
  · field_simp [Real.pi_ne_zero]
    <;> ring

private theorem prime_ratio_le (n : ℕ) :
    (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ) ^ 2) / (1 - 1 / (p : ℝ) ^ 2)) ≤
      (5 / 2 : ℝ) := by
  rw [← prod_subtype_of_mem (fun p : ℕ =>
    (1 + 1 / (p : ℝ) ^ 2) / (1 - 1 / (p : ℝ) ^ 2))
    (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  have hpos (p : Nat.Primes) : 0 < 1 - 1 / (p : ℝ) ^ 2 := by
    have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have hp2 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hp2)
  apply prod_le_hasProd_of_nonneg
    (fun p _ => (div_pos (by positivity) (hpos p)).le) ?_ prime_ratio_product
  intro p _
  apply (le_div_iff₀ (hpos p)).mpr
  nlinarith [show 0 ≤ (1 : ℝ) / (p : ℝ) ^ 2 by positivity]

private theorem jordan_two_product (n : ℕ) :
    J 2 n = (n : ℝ) ^ 2 * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  unfold J
  norm_num [Real.rpow_neg, one_div]

private theorem mobius_weight_le_jordan (n : ℕ) :
    mobiusDivisorWeight n ≤ (5 / 2 : ℝ) * J 2 n := by
  rw [mobius_weight_product, jordan_two_product]
  have hnonneg : 0 ≤ ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
    apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hs : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hs)
  have h := mul_le_mul_of_nonneg_right (prime_ratio_le n) hnonneg
  rw [prod_div_distrib] at h
  have hden : (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hs : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    exact (sub_pos.mpr ((div_lt_one (by positivity)).mpr hs)).ne'
  rw [div_mul_cancel₀ _ hden] at h
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℝ))
  nlinarith

/-- Finite multiples inversion has a universal Jordan-weighted estimate with
linear cutoff loss and the exact factor five halves. -/
theorem weighted_jordan_coercivity (N : ℕ) (b : ℕ → ℂ) :
    (∑ n ∈ Ioc 0 N, (n : ℝ) ^ 3 * ‖b n‖ ^ 2) ≤
      (5 / 2 : ℝ) * (N : ℝ) *
        ∑ d ∈ Ioc 0 N, J 2 d * ‖multipleTransform N b d‖ ^ 2 := by
  calc
    _ ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N,
        mobiusDivisorWeight d * ‖multipleTransform N b d‖ ^ 2 :=
      weighted_multiple_inversion N b
    _ ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N,
        ((5 / 2 : ℝ) * J 2 d) * ‖multipleTransform N b d‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      apply sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_right (mobius_weight_le_jordan d) (sq_nonneg _)
    _ = _ := by simp_rw [mul_assoc]; rw [← mul_sum]; ring

#print axioms weighted_jordan_coercivity

end D5.S3.Observer.Hilbert.MobiusJordanCoercivity
