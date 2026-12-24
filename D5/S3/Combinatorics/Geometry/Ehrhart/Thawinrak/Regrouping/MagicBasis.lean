/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/MagicBasis
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Magic Basis for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.MinkowskiSums
import Mathlib.Algebra.Polynomial.Eval.Degree

set_option autoImplicit false

open Finset Polynomial ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

variable {R A : Type} [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A]

private theorem phi_degree (a : ℕ) : (phi a).natDegree ≤ a := by
  unfold phi
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    (∑ i ∈ range a, (1 - C (i : ℚ) * (1 - X)).natDegree) ≤
        ∑ _i ∈ range a, 1 := by
      apply sum_le_sum
      intro i _
      have h : (1 - X : ℚ[X]).natDegree ≤ 1 :=
        natDegree_sub_le_of_le (show (1 : ℚ[X]).natDegree ≤ 1 by simp)
          (show (X : ℚ[X]).natDegree ≤ 1 by simp)
      exact natDegree_sub_le_of_le (show (1 : ℚ[X]).natDegree ≤ 1 by simp)
        ((natDegree_C_mul_le _ _).trans h)
    _ = a := by simp

private theorem psi_degree (b v : ℕ) : (psi b v).natDegree ≤ b := by
  unfold psi
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    (∑ i ∈ range b, (C (v : ℚ) * X - C (i : ℚ) * (1 - X)).natDegree) ≤
        ∑ _i ∈ range b, 1 := by
      apply sum_le_sum
      intro i _
      have h : (1 - X : ℚ[X]).natDegree ≤ 1 :=
        natDegree_sub_le_of_le (show (1 : ℚ[X]).natDegree ≤ 1 by simp)
          (show (X : ℚ[X]).natDegree ≤ 1 by simp)
      exact natDegree_sub_le_of_le ((natDegree_C_mul_le _ _).trans (show (X : ℚ[X]).natDegree ≤ 1 by simp))
        ((natDegree_C_mul_le _ _).trans h)
    _ = b := by simp

theorem rawMagic_degree (N : R ⊕ A → Finset R) (v : A → ℕ) :
    (rawMagic N v).natDegree ≤ Fintype.card R := by
  unfold rawMagic
  apply natDegree_sum_le_of_forall_le
  intro q _
  have he := q.property.2
  rw [Fintype.sum_sum_type] at he
  refine le_trans ?_ he.le
  apply natDegree_mul_le_of_le
  · exact (natDegree_prod_le _ _).trans (sum_le_sum (fun i _ => phi_degree (q.val (.inl i))))
  · exact (natDegree_prod_le _ _).trans (sum_le_sum (fun j _ => psi_degree (q.val (.inr j)) (v j)))

noncomputable def magicExpansion (n : ℕ) (p : ℚ[X]) : ℚ[X] :=
  ∑ i ∈ range (n+1), C (p.coeff i) * X^i * (1+X)^(n-i)

theorem eval_magicExpansion (n : ℕ) (p : ℚ[X]) (hp : p.natDegree ≤ n)
    (t : ℚ) (ht : 1+t ≠ 0) :
    (magicExpansion n p).eval t = (1+t)^n * p.eval (t/(1+t)) := by
  change evalRingHom t (magicExpansion n p) = _
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), mul_sum]
  simp only [magicExpansion, map_sum, map_mul, map_pow, map_add, map_one, coe_evalRingHom, eval_C, eval_X]
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [div_pow]
  calc
    p.coeff i * t^i * (1+t)^(n-i) =
      (p.coeff i * t^i * (1+t)^(n-i)) * ((1+t)^i / (1+t)^i) := by
        rw [div_self (pow_ne_zero _ ht), mul_one]
    _ = ((1+t)^(n-i) * (1+t)^i) * (p.coeff i * (t^i / (1+t)^i)) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hle]

theorem ehrhart_eq_magicExpansion (N : R ⊕ A → Finset R) (v : A → ℕ) :
    ehrhartPolynomial N v = magicExpansion (Fintype.card R) (rawMagic N v) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨t, rfl⟩
  change (ehrhartPolynomial N v).eval (t : ℚ) =
    (magicExpansion (Fintype.card R) (rawMagic N v)).eval (t : ℚ)
  have ht : 1 + (t : ℚ) ≠ 0 := by positivity
  let w : ℚ := (t : ℚ)/(1+t)
  have h₁ : 1-w = (1+(t : ℚ))⁻¹ := by
    dsimp [w]
    field_simp
    ring
  have h₂ : w ≠ 1 := by
    intro he
    rw [he, sub_self] at h₁
    exact (inv_ne_zero ht) h₁.symm
  have h₃ : w/(1-w) = (t : ℚ) := by
    rw [h₁, div_inv_eq_mul]
    exact div_mul_cancel₀ _ ht
  rw [eval_magicExpansion _ _ (rawMagic_degree N v) _ ht]
  change _ = _ * (rawMagic N v).eval w
  rw [eval_rawMagic N v w h₂, h₃, h₁, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul]

theorem ehrhart_eq_regrouped_expansion (N : R ⊕ A → Finset R) (hN : Diagonal N)
    (v : A → ℕ) (postnikov13 : Postnikov13) (postnikov14 : Postnikov14) :
    ehrhartPolynomial N v = magicExpansion (Fintype.card R) (finalMagic N v) :=
  (ehrhart_eq_magicExpansion N v).trans
    (congrArg _ (rawMagic_eq_final N hN v postnikov13 postnikov14))

end ThawinrakRegroup
