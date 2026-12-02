/- GID: D5/S3/Factorization/VegaCoso/Prime
   generality: G
   mirror-B: D5/B/S3/Factorization/VegaCoso/Prime
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classify positive-evaluation factors of the base powers and corrected base powers. -/

import D5.S3.Factorization.VegaCoso.Symmetric
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace VegaCoso

open Polynomial
open LaurentPolynomial (T)

noncomputable section

def linearBase (n : ℕ) : ℤ[X] := C (n : ℤ) * X + C ((n : ℤ)^2 + 1)

def linearFactor : ℤ[X] := X - 1

theorem linearBase_prime {n : ℕ} (hn : 0 < n) : Prime (linearBase n) := by
  have hc : IsCoprime (n : ℤ) ((n : ℤ)^2 + 1) := ⟨-(n : ℤ), 1, by ring⟩
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  exact (irreducible_C_mul_X_add_C hn' hc.isRelPrime).prime

theorem linearFactor_prime : Prime linearFactor := by
  simpa [linearFactor] using (prime_X_sub_C (1 : ℤ))

@[simp] theorem symmetricEval_linearBase (n : ℕ) :
    symmetricEval (linearBase n) = symmetricBase n := by
  have hT : (T 1 : IntegralLaurent) * T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hT2 : (T 1 : IntegralLaurent)^2 * T (-1) = T 1 := by
    rw [pow_two, mul_assoc, hT, mul_one]
  conv_rhs =>
    simp only [symmetricBase, shift, base_eq, map_add, map_mul, map_pow,
      toLaurent_C, toLaurent_X, add_mul, mul_assoc, hT, hT2, mul_one]
  rw [linearBase, map_add, map_mul, symmetricEval_C, symmetricEval_C, symmetricEval_X,
    pairSum, mul_add]
  simp only [map_add, map_pow]
  ring

@[simp] theorem symmetricEval_linearFactor :
    symmetricEval linearFactor = signedFactor := by
  have hT : (T 1 : IntegralLaurent) * T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hT2 : (T 1 : IntegralLaurent)^2 * T (-1) = T 1 := by
    rw [pow_two, mul_assoc, hT, mul_one]
  rw [linearFactor, map_sub, map_one, symmetricEval_X, signedFactor, shift, quadratic,
    map_add, map_sub, map_pow, map_one, toLaurent_X,
    add_mul, sub_mul, hT2, hT, one_mul, pairSum]
  ring

private theorem factors_of_prime_power {b p q : ℤ[X]} (hb : Prime b) (k : ℕ)
    (h : p * q = b^k) :
    ∃ a ≤ k, ∃ u : (ℤ[X])ˣ, p * ↑u = b^a ∧ q = ↑u * b^(k-a) := by
  obtain ⟨a, ha, u, hu⟩ := (dvd_prime_pow hb k).mp (show p ∣ b^k from ⟨q, h.symm⟩)
  have hp : p ≠ 0 := by
    intro hz
    apply pow_ne_zero a hb.ne_zero
    simpa [hz] using hu.symm
  refine ⟨a, ha, u, hu, mul_left_cancel₀ hp ?_⟩
  rw [h, ← mul_assoc, hu, ← pow_add, Nat.add_sub_of_le ha]

private theorem positive_eval_unit {p q : ℤ[X]} (u : (ℤ[X])ˣ)
    (hu : p * ↑u = q) (hp : 0 < p.eval 2) (hq : 0 < q.eval 2) : p = q := by
  obtain ⟨a, ha, ha'⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hs : a = 1 ∨ a = -1 := Int.isUnit_iff.mp ha
  have he := congrArg (Polynomial.eval (2 : ℤ)) hu
  rw [← ha', eval_mul, eval_C] at he
  rcases hs with rfl | rfl
  · simpa [← ha'] using hu
  · nlinarith only [he, hp, hq]

/-- Prime-power factorization in ℤ[Y], with the unit fixed by positive evaluation at two. -/
theorem positive_factors_of_linearBase_power {n : ℕ} (hn : 0 < n) (k : ℕ) {p q : ℤ[X]}
    (hp : 0 < p.eval 2) (h : p * q = linearBase n ^ k) :
    ∃ a ≤ k, p = linearBase n ^ a ∧ q = linearBase n ^ (k-a) := by
  have hb := linearBase_prime hn
  have hpos : 0 < (linearBase n).eval 2 := by
    simp only [linearBase, eval_add, eval_mul, eval_C, eval_X]
    positivity
  obtain ⟨a, ha, u, hu, hq⟩ := factors_of_prime_power hb k h
  have he : p = linearBase n ^ a :=
    positive_eval_unit u hu hp (by rw [eval_pow]; exact pow_pos hpos _)
  refine ⟨a, ha, he, mul_left_cancel₀ (pow_ne_zero a hb.ne_zero) ?_⟩
  rw [← he, h, he, ← pow_add, Nat.add_sub_of_le ha]

/-- Exactly one of the displayed factors carries the linear factor used in the construction. -/
theorem positive_factors_of_linearBase_power_mul {n : ℕ} (hn : 0 < n) (k : ℕ)
    {p q : ℤ[X]} (hp : 0 < p.eval 2) (hq : 0 < q.eval 2)
    (h : p * q = linearBase n ^ k * linearFactor) :
    ∃ a ≤ k, (p = linearBase n ^ a * linearFactor ∧ q = linearBase n ^ (k-a)) ∨
      (q = linearBase n ^ a * linearFactor ∧ p = linearBase n ^ (k-a)) := by
  have hv := linearFactor_prime
  have hdiv : linearFactor ∣ p * q := ⟨linearBase n ^ k, by rw [h, mul_comm]⟩
  have hv2 : linearFactor.eval 2 = 1 := by simp [linearFactor]
  have recover {s t : ℤ[X]} (hs : 0 < s.eval 2) (hst : s * t = linearBase n ^ k * linearFactor)
      (hd : linearFactor ∣ s) :
      ∃ a ≤ k, s = linearBase n ^ a * linearFactor ∧ t = linearBase n ^ (k-a) := by
    obtain ⟨r, rfl⟩ := hd
    have he : r * t = linearBase n ^ k := by
      apply mul_left_cancel₀ hv.ne_zero
      rw [← mul_assoc, hst, mul_comm]
    have hr : 0 < r.eval 2 := by simpa [eval_mul, hv2] using hs
    obtain ⟨a, ha, rfl, rfl⟩ := positive_factors_of_linearBase_power hn k hr he
    exact ⟨a, ha, mul_comm _ _, rfl⟩
  rcases hv.dvd_mul.mp hdiv with hd | hd
  · obtain ⟨a, ha, ha'⟩ := recover hp h hd
    exact ⟨a, ha, Or.inl ha'⟩
  · obtain ⟨a, ha, ha'⟩ := recover hq ((mul_comm _ _).trans h) hd
    exact ⟨a, ha, Or.inr ha'⟩

end

end VegaCoso
