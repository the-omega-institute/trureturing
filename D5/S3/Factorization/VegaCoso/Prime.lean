/- GID: D5/S3/Factorization/VegaCoso/Prime
   generality: G
   mirror-B: D5/B/S3/Factorization/VegaCoso/Prime
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Represent symmetric Laurent sums and classify positive factors. -/

import D5.S3.Factorization.VegaCoso.Threshold
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace VegaCoso

open Polynomial
open LaurentPolynomial (T)

noncomputable section

def pairSum (j : ℤ) : IntegralLaurent := T j + T (-j)

def symmetricEval : ℤ[X] →+* IntegralLaurent :=
  eval₂RingHom LaurentPolynomial.C (pairSum 1)

def LaurentSymmetric (p : IntegralLaurent) : Prop := ∀ j, p.coeff (-j) = p.coeff j

@[simp] theorem symmetricEval_C (c : ℤ) :
    symmetricEval (C c) = LaurentPolynomial.C c := eval₂_C _ _

@[simp] theorem symmetricEval_X : symmetricEval X = pairSum 1 := eval₂_X _ _

theorem pairSum_mul (j : ℤ) :
    pairSum 1 * pairSum j = pairSum (j + 1) + pairSum (j - 1) := by
  simp only [pairSum, add_mul, mul_add, ← LaurentPolynomial.T_add]
  rw [show 1 + j = j + 1 by omega, show 1 + -j = -(j - 1) by omega,
    show -1 + j = j - 1 by omega, show -1 + -j = -(j + 1) by omega]
  ac_rfl

private theorem pairSum_mem_range (j : ℕ) : pairSum j ∈ symmetricEval.range := by
  induction j using Nat.twoStepInduction with
  | zero =>
    refine ⟨C 2, ?_⟩
    rw [symmetricEval_C, pairSum, Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero,
      show (2 : ℤ) = 1 + 1 by decide, map_add, map_one]
  | one => exact ⟨X, symmetricEval_X⟩
  | more j h0 h1 =>
    have h := symmetricEval.range.sub_mem
      (symmetricEval.range.mul_mem ⟨X, symmetricEval_X⟩ h1) h0
    rw [pairSum_mul] at h
    have hsub : ((j + 1 : ℕ) : ℤ) - 1 = j := by omega
    rw [hsub, add_sub_cancel_right] at h
    have hi : (((j + 2 : ℕ) : ℤ)) = (j : ℤ) + 1 + 1 := by omega
    rw [hi]
    exact h

/-- Every symmetric Laurent polynomial with integer exponents is a polynomial in T + T⁻¹. -/
theorem symmetricEval_surjective_on {p : IntegralLaurent} (hp : LaurentSymmetric p) :
    p ∈ symmetricEval.range := by
  classical
  let s := p.coeff.support.filter (0 < ·)
  let term (j : ℤ) := LaurentPolynomial.C (p.coeff j) * pairSum j
  have ht (j : ℤ) (hj : j ∈ s) : term j ∈ symmetricEval.range := by
    have hpos := (Finset.mem_filter.mp hj).2
    have he : (j.toNat : ℤ) = j := by omega
    exact symmetricEval.range.mul_mem ⟨C _, symmetricEval_C _⟩
      (he ▸ pairSum_mem_range j.toNat)
  have hsum : p = LaurentPolynomial.C (p.coeff 0) + ∑ j ∈ s, term j := by
    ext i
    have hterm (j : ℤ) :
        (term j).coeff i = (if j = i then p.coeff j else 0) +
          (if -j = i then p.coeff j else 0) := by
      simp only [term, pairSum, mul_add, AddMonoidAlgebra.coeff_add,
        ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.add_apply, Finsupp.single_apply]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.C_apply]
    change p.coeff i = (if i = 0 then p.coeff 0 else 0) +
      (∑ j ∈ s, term j).coeff i
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [hterm, Finset.sum_add_distrib]
    simp_rw [show ∀ j : ℤ, -j = i ↔ j = -i by intro j; omega]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    by_cases hi : i = 0
    · subst i
      simp [s]
    · have hleft : (if i ∈ s then p.coeff i else 0) =
          if 0 < i then p.coeff i else 0 := by simp [s, Finsupp.mem_support_iff]; grind
      have hright : (if -i ∈ s then p.coeff (-i) else 0) =
          if i < 0 then p.coeff i else 0 := by
        simp [s, Finsupp.mem_support_iff, hp i]
        grind
      rw [hleft, hright, ite_eq_right hi, zero_add]
      rcases lt_or_gt_of_ne hi with h | h
      · simp [h, not_lt.mpr h.le]
      · simp [h, not_lt.mpr h.le]
  rw [hsum]
  exact symmetricEval.range.add_mem ⟨C _, symmetricEval_C _⟩
    (symmetricEval.range.sum_mem fun j hj => ht j hj)

private theorem coeff_mul_pairSum (p : IntegralLaurent) (j : ℤ) :
    (p * pairSum 1).coeff j = p.coeff (j - 1) + p.coeff (j + 1) := by
  rw [pairSum, mul_add, AddMonoidAlgebra.coeff_add]
  simp only [T, AddMonoidAlgebra.coeff_mul_single_apply, Finsupp.add_apply, mul_one, neg_neg,
    sub_eq_add_neg]

private theorem pairSum_pow_top (k : ℕ) :
    (pairSum 1 ^ k).coeff (k : ℤ) = 1 ∧
      ∀ j : ℤ, (k : ℤ) < j → (pairSum 1 ^ k).coeff j = 0 := by
  induction k with
  | zero =>
    constructor
    · simp
    · intro j hj
      have hj' : (0 : ℤ) ≠ j := by omega
      rw [pow_zero, ← LaurentPolynomial.T_zero]
      simp only [LaurentPolynomial.T_apply, ite_eq_right hj']
  | succ k ih =>
    rw [pow_succ]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [coeff_mul_pairSum, show ((k + 1 : ℕ) : ℤ) - 1 = k by omega, ih.1, ih.2 _ (by omega),
        add_zero]
    · rw [coeff_mul_pairSum, ih.2 _ (by omega), ih.2 _ (by omega), add_zero]

private theorem coeff_symmetricEval_top (p : ℤ[X]) :
    (symmetricEval p).coeff p.natDegree = p.leadingCoeff := by
  classical
  let d := p.natDegree
  change (p.eval₂ LaurentPolynomial.C (pairSum 1)).coeff (d : ℤ) = p.leadingCoeff
  rw [eval₂_eq_sum, Polynomial.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hcoeff (i : ℕ) :
      (LaurentPolynomial.C (p.coeff i) * pairSum 1 ^ i).coeff (d : ℤ) =
        (pairSum 1 ^ i).coeff (d : ℤ) * p.coeff i := by
    rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
    simp [mul_comm]
  simp only [hcoeff]
  rw [Finset.sum_eq_single d, (pairSum_pow_top d).1, one_mul]
  · rfl
  · intro i hi hne
    have hi' := le_natDegree_of_mem_supp i hi
    rw [(pairSum_pow_top i).2 _ (by omega), zero_mul]
  · intro hd
    rw [notMem_support_iff.mp hd, mul_zero]

theorem symmetricEval_injective : Function.Injective symmetricEval := by
  apply (injective_iff_map_eq_zero symmetricEval).mpr
  intro p hp
  have h := coeff_symmetricEval_top p
  rw [hp, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
  exact leadingCoeff_eq_zero.mp h.symm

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
  obtain ⟨a, ha, u, hu⟩ := (dvd_prime_pow hb k).mp (show p ∣ linearBase n ^ k from ⟨q, h.symm⟩)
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
