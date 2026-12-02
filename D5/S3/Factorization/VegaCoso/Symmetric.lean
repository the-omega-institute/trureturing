/- GID: D5/S3/Factorization/VegaCoso/Symmetric
   generality: G
   mirror-B: D5/B/S3/Factorization/VegaCoso/Symmetric
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Represent symmetric integral Laurent polynomials uniquely in the symmetric generator. -/

import D5.S3.Factorization.VegaCoso.Laurent
import Mathlib.Algebra.Polynomial.Degree.Support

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

end

end VegaCoso
