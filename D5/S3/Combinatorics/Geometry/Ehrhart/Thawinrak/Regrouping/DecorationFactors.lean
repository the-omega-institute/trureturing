/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/DecorationFactors
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Decoration Factors for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.MagicBasis

set_option autoImplicit false

open Finset Polynomial ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

variable {R A : Type} [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A]

private theorem support_card {H : Finset R} :
    Fintype.card (Outside H) + Fintype.card (Inside H) = Fintype.card R := by
  rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe]
  have h := card_le_univ H
  omega

def anchoredSize {H : Finset R} (q : Inside H ⊕ A → ℕ) : ℕ :=
  (∑ i : Inside H, (q (.inl i) + 1)) + ∑ j : A, q (.inr j)

def unusedSize {H : Finset R} (q : Inside H ⊕ A → ℕ) : ℕ :=
  Fintype.card R - anchoredSize q

omit [DecidableEq A] in
theorem blockSize_eq_card (N : R ⊕ A → Finset R) (H : Finset R)
    (q : Inside H ⊕ A → ℕ) (hh : DemandHall (residual N H) q) (hp : Positive q) :
    (∑ l, blockSize (fun i => q (.inl i)-1) (fun j => q (.inr j)) (unusedSize q) l) =
      Fintype.card R := by
  classical
  have hsum : (∑ l, q l) ≤ Fintype.card (Outside H) :=
    (hh univ).trans (card_le_univ _)
  rw [Fintype.sum_sum_type] at hsum
  have hcard := support_card (H := H)
  have hsize : anchoredSize q ≤ Fintype.card R := by
    unfold anchoredSize
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ]
    omega
  have hp' (i : Inside H) : q (.inl i) - 1 + 2 = q (.inl i) + 1 := by
    have := hp i
    omega
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [blockSize, hp']
  change unusedSize q + anchoredSize q = Fintype.card R
  exact Nat.sub_add_cancel hsize

open Classical in
noncomputable def decorationSum (N : R ⊕ A → Finset R) (v : A → ℕ) : ℚ[X] :=
  ∑ H : Finset R, ∑ k : Grid (Inside H ⊕ A) (Fintype.card (Outside H)),
    if DemandHall (residual N H) (values k) ∧ Positive (values k) then
      assembledSum (fun i => (k (.inl i) : ℕ)-1) (fun j => (k (.inr j) : ℕ))
        v (unusedSize (values k)) (Fintype.card R)
    else 0

theorem decorationSum_eq_final (N : R ⊕ A → Finset R) (v : A → ℕ) :
    decorationSum N v = C ((Fintype.card R).factorial : ℚ) * finalMagic N v := by
  classical
  unfold decorationSum finalMagic
  simp only [mul_sum, mul_ite, mul_zero]
  apply sum_congr rfl
  intro H _
  apply sum_congr rfl
  intro k _
  split_ifs with h
  · exact (assembledSum_source_unconditional _ _ v _ _
      (blockSize_eq_card N H (values k) h.1 h.2)).trans (mul_assoc _ _ _)
  · rfl

theorem magicExpansion_injective (n : ℕ) {p q : ℚ[X]}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (he : magicExpansion n p = magicExpansion n q) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  let f (t : ℕ) : ℚ := (t : ℚ) / (1+t)
  have hf : Function.Injective f := by
    intro a b h
    have ha : 1 + (a : ℚ) ≠ 0 := by positivity
    have hb : 1 + (b : ℚ) ≠ 0 := by positivity
    change (a : ℚ)/(1+a) = (b : ℚ)/(1+b) at h
    have hc := (div_eq_div_iff ha hb).mp h
    have hd : (a : ℚ) = (b : ℚ) := by linarith
    exact_mod_cast hd
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨t, rfl⟩
  have ht : 1 + (t : ℚ) ≠ 0 := by positivity
  have ht' := congrArg (eval (t : ℚ)) he
  rw [eval_magicExpansion n p hp _ ht, eval_magicExpansion n q hq _ ht] at ht'
  exact mul_left_cancel₀ (pow_ne_zero _ ht) ht'

theorem decorationSum_coeff (N : R ⊕ A → Finset R) (hN : Diagonal N) (v : A → ℕ)
    (postnikov13 : Postnikov13) (postnikov14 : Postnikov14)
    (p : ℚ[X]) (hp : p.natDegree ≤ Fintype.card R)
    (hmagic : ehrhartPolynomial N v = magicExpansion (Fintype.card R) p)
    (i : ℕ) :
    (decorationSum N v).coeff i = ((Fintype.card R).factorial : ℚ) * p.coeff i := by
  have he := rawMagic_eq_final N hN v postnikov13 postnikov14
  have hq : (finalMagic N v).natDegree ≤ Fintype.card R := he ▸ rawMagic_degree N v
  have hmatch := magicExpansion_injective (Fintype.card R) hq hp
    ((ehrhart_eq_regrouped_expansion N hN v postnikov13 postnikov14).symm.trans hmagic)
  rw [decorationSum_eq_final, hmatch, coeff_C_mul]

end ThawinrakRegroup
