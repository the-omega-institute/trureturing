/- GID: D5/S3/Combinatorics/BinomialBases/BellSkanderaRankTwo
   generality: G
   mirror-B: D5/B/S3/Combinatorics/BinomialBases/BellSkanderaRankTwo
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Analytic/RealRootedCoefficientNewton.esymm_mul_esymm_le_sq_esymm]
   utility: none
   digest: The cubic coefficient satisfies the rank-two Kruskal–Katona threshold. -/

import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic
import D5.S3.Analytic.RealRootedCoefficientNewton

/-! # The rank-two Kruskal–Katona bound for real-rooted polynomials

The ordinary Newton inequalities give the binomial threshold away from the
smallest admissible vertex count. At that count, a bound for the signed third
moment of the shifted reciprocal roots leaves less than one coefficient unit
of error.
-/

set_option autoImplicit false

open scoped BigOperators
open Finset Polynomial

namespace D5.S3.Combinatorics.BinomialBases.BellSkanderaRankTwo

open D5.S3.Analytic.RealRootedCoefficientNewton (esymm_mul_esymm_le_sq_esymm)

private theorem cube_bound {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    ∑ i, y i ^ 3 ≤ (∑ i, y i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
  classical
  let S := ∑ i, y i ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  calc
    (∑ i, y i ^ 3) ≤ ∑ i, y i ^ 2 * Real.sqrt S := ?_
    _ = _ := (Finset.sum_mul ..).symm
  apply sum_le_sum
  intro i _
  have hsq : y i ^ 2 ≤ S := single_le_sum (fun j _ => sq_nonneg (y j)) (mem_univ i)
  have hy : y i ≤ Real.sqrt S := by
    by_contra! h
    have := mul_self_lt_mul_self (Real.sqrt_nonneg S) h
    nlinarith [Real.sq_sqrt hS]
  simpa only [show ∀ t : ℝ, t ^ 2 * t = t ^ 3 by intro t; ring] using
    mul_le_mul_of_nonneg_left hy (sq_nonneg (y i))

private theorem shifted_moments {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ i, (x i - 1) ^ 2) = (∑ i, x i ^ 2) - 2 * (∑ i, x i) + Fintype.card ι ∧
    (∑ i, (x i - 1) ^ 3) =
      (∑ i, x i ^ 3) - 3 * (∑ i, x i ^ 2) + 3 * (∑ i, x i) - Fintype.card ι := by
  constructor
  · calc
      _ = ∑ i, (x i ^ 2 - 2 * x i + 1) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const,
          card_univ, nsmul_eq_mul, mul_one]
  · calc
      _ = ∑ i, (x i ^ 3 - 3 * x i ^ 2 + 3 * x i - 1) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const,
          card_univ, nsmul_eq_mul, mul_one]

private theorem moment_gap {ι : Type*} [Fintype ι] (y : ι → ℝ) {r δ : ℝ}
    (hr : 1 ≤ r) (hδ : 1 ≤ δ) (hS : ∑ i, y i ^ 2 = 2 * r - δ) :
    6 * r - δ + (∑ i, y i ^ 3) < 3 * r * (r + 3) / 2 + 3 := by
  have hnonneg : 0 ≤ 2 * r - δ := hS ▸ sum_nonneg (fun i _ => sq_nonneg (y i))
  have hroot : Real.sqrt (2 * r - 1) ≤ (r + 2) / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (r - 2)]
  have h := cube_bound y
  rw [hS] at h
  have hmono : (2 * r - δ) * Real.sqrt (2 * r - δ) ≤ (2 * r - 1) * ((r + 2) / 2) :=
    mul_le_mul (by linarith) ((Real.sqrt_le_sqrt (by linarith)).trans hroot)
      (Real.sqrt_nonneg _) (by linarith)
  have hgap : 3 * r * (r - 1) / 2 + 4 - (2 * r - 1) * ((r + 2) / 2) =
      ((r - 3) ^ 2 + 1) / 2 := by ring
  have hstrict : (2 * r - 1) * ((r + 2) / 2) < 3 * r * (r - 1) / 2 + 4 := by
    linarith only [hgap, sq_nonneg (r - 3)]
  linarith only [(h.trans hmono).trans_lt hstrict, hδ]

private theorem round_multiples_of_three {u v : ℤ} (h : (3 * u : ℝ) < 3 * v + 3) :
    3 * u ≤ 3 * v := by
  have hreal : (u : ℝ) < (v : ℝ) + 1 := by linarith
  have hint : u < v + 1 := by exact_mod_cast hreal
  omega

private theorem eval_newton (ι : Type*) [Fintype ι] (x : ι → ℝ) (k : ℕ) :
    (k : ℝ) * (((Finset.univ : Finset ι).val.map x).esymm k) = (-1 : ℝ) ^ (k + 1) *
      ∑ a ∈ Finset.antidiagonal k with a.1 < k, (-1 : ℝ) ^ a.1 *
        (((Finset.univ : Finset ι).val.map x).esymm a.1) * (∑ i, x i ^ a.2) := by
  classical
  have h := congrArg (MvPolynomial.aeval x : MvPolynomial ι ℝ →ₐ[ℝ] ℝ)
    (MvPolynomial.mul_esymm_eq_sum ι ℝ k)
  simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X]
    using h

private theorem first_moments (s : Multiset ℝ) :
    s.esymm 1 = ∑ i : s, (i : ℝ) ∧
    2 * s.esymm 2 = (s.esymm 1) ^ 2 - (∑ i : s, (i : ℝ) ^ 2) ∧
    3 * s.esymm 3 = (∑ i : s, (i : ℝ) ^ 3) -
      s.esymm 1 * (∑ i : s, (i : ℝ) ^ 2) + s.esymm 2 * s.esymm 1 := by
  classical
  have hn (k : ℕ) := eval_newton s (fun i : s => (i : ℝ)) k
  simp only [Multiset.map_univ_coe] at hn
  have h1 : {a ∈ Finset.antidiagonal 1 | a.1 < 1} = {(0, 1)} := by decide
  have h2 : {a ∈ Finset.antidiagonal 2 | a.1 < 2} = {(0, 2), (1, 1)} := by decide
  have h3 : {a ∈ Finset.antidiagonal 3 | a.1 < 3} = {(0, 3), (1, 2), (2, 1)} := by decide
  have he1 : s.esymm 1 = ∑ i : s, (i : ℝ) := by
    have h := hn 1
    rw [h1] at h
    simpa using h
  refine ⟨he1, ?_, ?_⟩
  · have h := hn 2
    rw [h2] at h
    norm_num [← he1] at h
    linarith
  · have h := hn 3
    rw [h3] at h
    norm_num [← he1] at h
    linarith

private theorem choose_three (a : ℕ) (ha : 2 ≤ a) :
    (a.choose 3 : ℝ) = (a : ℝ) * (a - 1) * (a - 2) / 6 := by
  have h : (a.choose 3 : ℝ) * 3 = (a.choose 2 : ℝ) * ((a - 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq a 2
  rw [Nat.cast_sub ha, Nat.cast_choose_two] at h
  linarith

private theorem close_case (s : Multiset ℝ) {a b c : ℕ}
    (ha : 3 ≤ a) (hb : b < a) (hd : s.card ≤ a)
    (h1 : s.esymm 1 = (a : ℝ) + 1)
    (h2 : s.esymm 2 = (a.choose 2 : ℝ) + b)
    (h3 : s.esymm 3 = (c : ℝ)) : c ≤ a.choose 3 + b.choose 2 := by
  let r : ℝ := (a : ℝ) - b
  let δ : ℝ := (a : ℝ) + 1 - s.card
  have hr : 1 ≤ r := by
    have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hb
    dsimp [r]
    linarith
  have hδ : 1 ≤ δ := by
    have : (s.card : ℝ) ≤ a := by exact_mod_cast hd
    dsimp [δ]
    linarith
  obtain ⟨h₁, h₂, h₃⟩ := first_moments s
  obtain ⟨hSq, hCube⟩ := shifted_moments (fun i : s => (i : ℝ))
  rw [Multiset.card_coe, ← h₁, h1] at hSq hCube
  rw [h1, h2, Nat.cast_choose_two] at h₂
  rw [h1, h2, h3, Nat.cast_choose_two] at h₃
  have hP2 : (∑ i : s, (i : ℝ) ^ 2) = (a : ℝ) + 1 + 2 * r := by
    dsimp [r]
    linarith
  rw [hP2] at hSq hCube h₃
  have hS : (∑ i : s, ((i : ℝ) - 1) ^ 2) = 2 * r - δ := by
    dsimp [δ]
    linarith
  have hgap := moment_gap (fun i : s => (i : ℝ) - 1) hr hδ hS
  have hshift : (∑ i : s, (i : ℝ) ^ 3) - ((a : ℝ) + 1) =
      6 * r - δ + (∑ i : s, ((i : ℝ) - 1) ^ 3) := by
    dsimp [δ]
    linarith
  rw [← hshift] at hgap
  -- The cubic moment and its threshold are both integer multiples of three.
  have hNewton : (∑ i : s, (i : ℝ) ^ 3) - ((a : ℝ) + 1) =
      3 * ((c : ℝ) - ((a + 1).choose 3 : ℝ) + ((a : ℝ) + 1) * r) := by
    rw [choose_three (a + 1) (by omega), Nat.cast_add, Nat.cast_one]
    dsimp [r]
    linarith
  have hThreshold : 3 * r * (r + 3) / 2 =
      3 * ((a.choose 3 : ℝ) + (b.choose 2 : ℝ) - ((a + 1).choose 3 : ℝ) +
        ((a : ℝ) + 1) * r) := by
    rw [Nat.choose_succ_succ', Nat.cast_add, Nat.cast_choose_two ℝ a, Nat.cast_choose_two ℝ b]
    dsimp [r]
    ring
  rw [hNewton, hThreshold] at hgap
  have hRounded : 3 * ((c : ℤ) - ((a + 1).choose 3 : ℤ) + ((a : ℤ) + 1) * (a - b))
      ≤ 3 * ((a.choose 3 : ℤ) + (b.choose 2 : ℤ) - ((a + 1).choose 3 : ℤ) +
        ((a : ℤ) + 1) * (a - b)) := by
    apply round_multiples_of_three
    push_cast
    exact hgap
  have hc : (c : ℤ) ≤ (a.choose 3 : ℤ) + (b.choose 2 : ℤ) := by linarith
  exact_mod_cast hc

private theorem splits_reverse (p : ℝ[X]) (hp : p.Splits) : p.reverse.Splits := by
  have hlinear (x : ℝ) : (X - C x).reverse.Splits := by
    rw [sub_eq_add_neg, ← map_neg, reverse_add_C]
    have hX : (X : ℝ[X]).reverse = 1 := by
      have hOne : (1 : ℝ[X]).reverse = 1 := by
        simpa only [C_1] using reverse_C (1 : ℝ)
      simpa only [one_mul, hOne] using reverse_mul_X (1 : ℝ[X])
    simp only [natDegree_X, pow_one, hX]
    by_cases hx : x = 0
    · simp [hx]
    · have h : (1 : ℝ[X]) + C (-x) * X = C (-x) * (X + C ((-x)⁻¹)) := by
        rw [mul_add, ← map_mul, mul_inv_cancel₀ (neg_ne_zero.mpr hx), map_one, add_comm]
      rw [h]
      exact (Splits.C _).mul (Splits.X_add_C _)
  have hm (s : Multiset ℝ) : ((s.map fun x => X - C x).prod).reverse.Splits := by
    induction s using Multiset.induction_on with
    | empty =>
      simpa only [Multiset.map_zero, Multiset.prod_zero, ← C_1, reverse_C] using (Splits.C (1 : ℝ))
    | cons x s ih =>
      simpa only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain] using
        (hlinear x).mul ih
  rw [hp.eq_prod_roots, reverse_mul_of_domain, reverse_C]
  exact (Splits.C _).mul (hm _)

private theorem reverse_vieta {p : ℝ[X]} (hp : p.Splits) (h0 : p.coeff 0 ≠ 0) :
    ∃ s : Multiset ℝ, s.card = p.natDegree ∧
      ∀ k ≤ p.natDegree, p.coeff k = p.coeff 0 * s.esymm k := by
  have hz : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr h0)
  have hdeg : p.reverse.natDegree = p.natDegree := by rw [reverse_natDegree, hz, Nat.sub_zero]
  have hl : p.reverse.leadingCoeff = p.coeff 0 := by rw [reverse_leadingCoeff, trailingCoeff, hz]
  have hs := splits_reverse p hp
  refine ⟨p.reverse.roots.map Neg.neg, by simp [hs.natDegree_eq_card_roots.symm, hdeg], ?_⟩
  intro k hk
  have h := p.reverse.coeff_eq_esymm_roots_of_splits hs
    (k := p.natDegree - k) (by rw [hdeg]; omega)
  rw [coeff_reverse, revAt_le (Nat.sub_le ..), Nat.sub_sub_self hk, hl, hdeg,
    Nat.sub_sub_self hk, mul_assoc] at h
  rw [Multiset.esymm_neg]
  exact h

private theorem coefficient_newton {p : ℝ[X]} (hp : p.Splits)
    (h0 : p.coeff 0 = 1) (k : ℕ) (hk : k + 2 ≤ p.natDegree) :
    ((k : ℝ) + 2) * ((p.natDegree : ℝ) - k) * (p.coeff k * p.coeff (k + 2)) ≤
      ((k : ℝ) + 1) * ((p.natDegree : ℝ) - k - 1) * (p.coeff (k + 1)) ^ 2 := by
  obtain ⟨s, hs, hc⟩ := reverse_vieta hp (by rw [h0]; norm_num)
  rw [h0] at hc
  simp only [one_mul] at hc
  simpa only [hs, ← hc k (by omega), ← hc (k + 1) (by omega), ← hc (k + 2) hk]
    using esymm_mul_esymm_le_sq_esymm s k

private noncomputable def normalCoeff (p : ℝ[X]) (k : ℕ) : ℝ :=
  p.coeff k / (p.natDegree.choose k : ℝ)

private theorem normalized_newton {p : ℝ[X]} (hp : p.Splits)
    (h0 : p.coeff 0 = 1) (k : ℕ) (hk : k + 2 ≤ p.natDegree) :
    normalCoeff p k * normalCoeff p (k + 2) ≤ (normalCoeff p (k + 1)) ^ 2 := by
  let d := p.natDegree
  let C (i : ℕ) : ℝ := d.choose i
  have hC₀ : 0 < C k := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos (show k ≤ d by omega)
  have hC₁ : 0 < C (k + 1) := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos (show k + 1 ≤ d by omega)
  have hC₂ : 0 < C (k + 2) := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos hk
  have step (i : ℕ) (hi : i ≤ d) : C (i + 1) * (i + 1) = C i * ((d : ℝ) - i) := by
    have h : C (i + 1) * (i + 1) = C i * ((d - i : ℕ) : ℝ) := by
      dsimp [C]
      exact_mod_cast Nat.choose_succ_right_eq d i
    rwa [Nat.cast_sub hi] at h
  let L : ℝ := ((k : ℝ) + 2) * ((d : ℝ) - k)
  let R : ℝ := ((k : ℝ) + 1) * ((d : ℝ) - k - 1)
  have hL : 0 < L := by
    have hd : (k : ℝ) + 2 ≤ d := by exact_mod_cast hk
    dsimp [L]
    exact mul_pos (by positivity) (by linarith)
  have hscale : L * (C k * C (k + 2)) = R * C (k + 1) ^ 2 := by
    have h := step (k + 1) (by omega)
    push_cast at h
    dsimp [L, R]
    linear_combination (C (k + 2) * ((k : ℝ) + 2)) * -(step k (by omega)) +
      (C (k + 1) * ((k : ℝ) + 1)) * h
  change p.coeff k / C k * (p.coeff (k + 2) / C (k + 2)) ≤
    (p.coeff (k + 1) / C (k + 1)) ^ 2
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (mul_pos hC₀ hC₂) (sq_pos_of_pos hC₁)]
  apply le_of_mul_le_mul_left _ hL
  have h := mul_le_mul_of_nonneg_right (coefficient_newton hp h0 k hk) (sq_nonneg (C (k + 1)))
  nlinarith only [h, congrArg (fun t => (p.coeff (k + 1)) ^ 2 * t) hscale]

private theorem normalized_two_ge_one {p : ℝ[X]} (hp : p.Splits)
    (hpos : ∀ k ≤ p.natDegree, 0 < p.coeff k) (hd : 2 ≤ p.natDegree)
    (h0 : p.coeff 0 = 1) (htop : 1 ≤ p.leadingCoeff) : 1 ≤ normalCoeff p 2 := by
  let f := normalCoeff p
  have hf (k : ℕ) (hk : k ≤ p.natDegree) : 0 < f k :=
    div_pos (hpos k hk) (by exact_mod_cast Nat.choose_pos hk)
  have hf0 : f 0 = 1 := by simp [f, normalCoeff, h0]
  have hfd : 1 ≤ f p.natDegree := by
    rw [leadingCoeff] at htop
    simpa only [f, normalCoeff, Nat.choose_self, Nat.cast_one, div_one] using htop
  have propagate (j : ℕ)
      (hdown : f (j + 1) < f j) (hsmall : f (j + 1) < 1) :
      ∀ t : ℕ, j + t + 1 ≤ p.natDegree →
        f (j + t + 1) < f (j + t) ∧ f (j + t + 1) < 1 := by
    intro t
    induction t with
    | zero => simpa using (fun _ => And.intro hdown hsmall)
    | succ t ih =>
      intro ht
      obtain ⟨hdown', hsmall'⟩ := ih (by omega)
      have h := normalized_newton hp h0 (j + t) (by omega)
      change f (j + t) * f (j + t + 2) ≤ f (j + t + 1) ^ 2 at h
      have hcur := hf (j + t + 1) (by omega)
      have hfall : f (j + t + 2) < f (j + t + 1) := by
        by_contra! hle
        have := mul_le_mul_of_nonneg_left hle (hf (j + t) (by omega)).le
        nlinarith only [h, this, mul_lt_mul_of_pos_right hdown' hcur]
      simpa only [Nat.add_succ, ← Nat.add_assoc] using And.intro hfall (hfall.trans hsmall')
  have no_step (j : ℕ) (hj : j + 1 ≤ p.natDegree)
      (hdown : f (j + 1) < f j) : 1 ≤ f (j + 1) := by
    by_contra! hsmall
    have h := (propagate j hdown hsmall (p.natDegree - (j + 1)) (by omega)).2
    rw [show j + (p.natDegree - (j + 1)) + 1 = p.natDegree by omega] at h
    exact (not_lt_of_ge hfd) h
  have hf1 : 1 ≤ f 1 := by
    by_contra! h
    exact (not_lt_of_ge (no_step 0 (by omega) (by simpa [hf0] using h))) h
  by_contra! h
  exact (not_lt_of_ge (no_step 1 hd (h.trans_le hf1))) h

private theorem far_case {a b c : ℕ} (ha : 3 ≤ a) (hb : b < a)
    (h : 3 * ((a : ℝ) - 1) * (a + 2) * c ≤
      2 * ((a : ℝ) - 2) * ((a.choose 2 : ℝ) + b) ^ 2) :
    c ≤ a.choose 3 + b.choose 2 := by
  by_cases ha3 : a = 3
  · subst a
    have hb' : (b : ℝ) ≤ 2 := by exact_mod_cast (by omega : b ≤ 2)
    have hb0 : (0 : ℝ) ≤ b := by positivity
    norm_num at h
    have hc : (c : ℝ) < 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb') (by linarith : (0 : ℝ) ≤ b + 8)]
    have hc' : c < 2 := by exact_mod_cast hc
    norm_num
    omega
  let A : ℝ := a.choose 2
  let B : ℝ := a.choose 3
  have hA : A = (a : ℝ) * (a - 1) / 2 := Nat.cast_choose_two ℝ a
  have hB : B = (a : ℝ) * (a - 1) * (a - 2) / 6 := choose_three a (by omega)
  have ha4 : (4 : ℝ) ≤ a := by exact_mod_cast (by omega : 4 ≤ a)
  have hApos : 0 < A := by
    change (0 : ℝ) < (a.choose 2 : ℝ)
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ a)
  have hBpos : 0 < B := by
    change (0 : ℝ) < (a.choose 3 : ℝ)
    exact_mod_cast Nat.choose_pos ha
  have hD : 0 < A ^ 2 + A + 2 * B := by positivity
  have hL : 0 < 3 * ((a : ℝ) - 1) * (a + 2) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hCauchy : (B - 1 / 8) * (A + b) ^ 2 ≤
      (B + (b.choose 2 : ℝ)) * (A ^ 2 + A + 2 * B) := by
    rw [Nat.cast_choose_two]
    nlinarith only [sq_nonneg ((A + 1 / 2) * ((b : ℝ) - 1 / 2) - 2 * (B - 1 / 8))]
  have hCoeff : 2 * ((a : ℝ) - 2) * (A ^ 2 + A + 2 * B) ≤
      3 * ((a : ℝ) - 1) * (a + 2) * (B - 1 / 8) := by
    rw [hA, hB]
    have h₁ : 0 ≤ (a : ℝ) - 4 := by linarith
    have h₂ : 0 ≤ (a : ℝ) - 1 := by linarith
    have h₃ : 0 ≤ (a : ℝ) - 2 := by linarith
    nlinarith only [mul_nonneg h₁ (mul_nonneg h₂ (sq_nonneg ((a : ℝ) - 2))),
      mul_nonneg h₂ (mul_nonneg h₁ h₃), mul_nonneg h₁ h₂, h₂]
  have hCombined := (mul_le_mul_of_nonneg_right (show
    3 * ((a : ℝ) - 1) * (a + 2) * c ≤ 2 * ((a : ℝ) - 2) * (A + b) ^ 2 from h) hD.le).trans
      (le_trans (by
        nlinarith only [mul_le_mul_of_nonneg_right hCoeff (sq_nonneg (A + (b : ℝ)))])
        (show 3 * ((a : ℝ) - 1) * (a + 2) * ((B - 1 / 8) * (A + b) ^ 2) ≤
          3 * ((a : ℝ) - 1) * (a + 2) * ((B + (b.choose 2 : ℝ)) *
            (A ^ 2 + A + 2 * B)) from mul_le_mul_of_nonneg_left hCauchy hL.le))
  have hreal : (c : ℝ) ≤ (a.choose 3 : ℝ) + (b.choose 2 : ℝ) := by
    apply le_of_mul_le_mul_left _ (mul_pos hL hD)
    nlinarith only [hCombined]
  exact_mod_cast hreal

private theorem rank_two {p : ℝ[X]} (hp : p.Splits)
    (hpos : ∀ k ≤ p.natDegree, 0 < p.coeff k)
    (h0 : p.coeff 0 = 1) (htop : 1 ≤ p.leadingCoeff) (hd : 3 ≤ p.natDegree)
    {n a b c : ℕ} (hb : b < a)
    (h1 : p.coeff 1 = (n : ℝ))
    (h2 : p.coeff 2 = (a.choose 2 : ℝ) + b)
    (h3 : p.coeff 3 = (c : ℝ)) :
    c ≤ a.choose 3 + b.choose 2 := by
  let d := p.natDegree
  let A : ℝ := a.choose 2
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : 2 ≤ p.natDegree := by omega
  have hchoose : (d.choose 2 : ℝ) ≤ A + b := by
    have hc : (0 : ℝ) < (d.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hd2
    have := normalized_two_ge_one hp hpos hd2 h0 htop
    unfold normalCoeff at this
    simpa only [one_mul, h2, d, A] using (le_div_iff₀ hc).mp this
  have hda : d ≤ a := by
    by_contra! h
    have hcompare := Nat.choose_le_choose 2 (show a + 1 ≤ d by omega)
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm] at hcompare
    have hcast : (a.choose 2 : ℝ) + a ≤ (d.choose 2 : ℝ) := by exact_mod_cast hcompare
    have hbr : (b : ℝ) < a := by exact_mod_cast hb
    dsimp [A] at hchoose
    linarith
  have ha : 3 ≤ a := hd.trans hda
  have ha3 : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hdar : (d : ℝ) ≤ a := by exact_mod_cast hda
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hna' : 2 * (d : ℝ) * (A + b) ≤ ((d : ℝ) - 1) * (n : ℝ) ^ 2 := by
    simpa [h0, h1, h2, d, A] using coefficient_newton hp h0 0 hd2
  have hA : A = (a : ℝ) * (a - 1) / 2 := Nat.cast_choose_two ℝ a
  have hvertex : (a : ℝ) * ((a : ℝ) - 1) ≤ ((a : ℝ) - 1) * (n : ℝ) ^ 2 / a := by
    have ha0 : (0 : ℝ) < a := by linarith
    apply (le_div_iff₀ ha0).mpr
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < d by linarith)
    have hp1 := mul_le_mul_of_nonneg_left hna' ha0.le
    have hp2 := mul_le_mul_of_nonneg_right hdar (sq_nonneg (n : ℝ))
    have hp3 := mul_nonneg (show (0 : ℝ) ≤ a * d by positivity) hb0
    rw [hA] at hp1
    nlinarith only [hp1, hp2, hp3]
  have hna : a ≤ n := by
    have hs : (a : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (a : ℝ) - 1 by linarith)
      have hh := (le_div_iff₀ (show (0 : ℝ) < a by linarith)).mp hvertex
      nlinarith only [hh]
    by_contra! h
    have hnr : (n : ℝ) < a := by exact_mod_cast h
    nlinarith only [hs, mul_self_lt_mul_self (Nat.cast_nonneg n) hnr]
  have hnewton : 3 * ((d : ℝ) - 1) * (n : ℝ) * (c : ℝ) ≤
      2 * ((d : ℝ) - 2) * (A + b) ^ 2 := by
    have h := coefficient_newton hp h0 1 hd
    norm_num [h1, h2, h3] at h
    dsimp [d, A]
    nlinarith only [h]
  have hnew : 3 * ((a : ℝ) - 1) * (n : ℝ) * (c : ℝ) ≤
      2 * ((a : ℝ) - 2) * (A + b) ^ 2 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (d : ℝ) - 1 by linarith)
    have hM := mul_le_mul_of_nonneg_left hnewton (show (0 : ℝ) ≤ (a : ℝ) - 1 by linarith)
    have hD : ((a : ℝ) - 1) * ((d : ℝ) - 2) ≤ ((d : ℝ) - 1) * ((a : ℝ) - 2) := by
      nlinarith only [hdar]
    have hQ := mul_le_mul_of_nonneg_right hD (sq_nonneg (A + (b : ℝ)))
    nlinarith only [hM, hQ]
  by_cases hbz : b = 0
  · subst b
    have hn' : (a : ℝ) ≤ n := by exact_mod_cast hna
    have hM := mul_le_mul_of_nonneg_right hn'
      (show (0 : ℝ) ≤ 3 * ((a : ℝ) - 1) * (c : ℝ) by
        exact mul_nonneg (by linarith) (Nat.cast_nonneg c))
    have hB : (a.choose 3 : ℝ) = (a : ℝ) * (a - 1) * (a - 2) / 6 :=
      choose_three a (by omega)
    have hc : (c : ℝ) ≤ (a.choose 3 : ℝ) := by
      apply le_of_mul_le_mul_left _ (show 0 < 3 * ((a : ℝ) - 1) * a by
        exact mul_pos (by linarith) (by linarith))
      simp only [Nat.cast_zero, add_zero] at hnew
      rw [hA] at hnew
      rw [hB]
      nlinarith only [hnew, hM]
    simpa using (show c ≤ a.choose 3 by exact_mod_cast hc)
  have hna1 : a + 1 ≤ n := by
    by_contra! h
    have hEq : n = a := by omega
    rw [hEq, hA] at hna'
    have hBpos : (0 : ℝ) < b := by exact_mod_cast (Nat.pos_of_ne_zero hbz)
    nlinarith only [hna', mul_le_mul_of_nonneg_right hdar (sq_nonneg (a : ℝ)),
      mul_pos (show (0 : ℝ) < d by linarith) hBpos]
  by_cases hEq : n = a + 1
  · obtain ⟨s, hs, hc⟩ := reverse_vieta hp (by rw [h0]; norm_num)
    rw [h0] at hc
    simp only [one_mul] at hc
    refine close_case s ha hb (hs ▸ hda) ?_ ?_ ?_
    · rw [← hc 1 (by omega), h1, hEq, Nat.cast_add, Nat.cast_one]
    · rw [← hc 2 (by omega), h2]
    · rw [← hc 3 hd, h3]
  have hn' : (a : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : a + 2 ≤ n)
  apply far_case ha hb
  have hM := mul_le_mul_of_nonneg_right hn'
    (show (0 : ℝ) ≤ 3 * ((a : ℝ) - 1) * (c : ℝ) by
      exact mul_nonneg (by linarith) (Nat.cast_nonneg c))
  nlinarith only [hM, hnew]

/-- The rank-two Kruskal–Katona bound for a real-rooted polynomial of any degree. -/
theorem coeff_three_le_rankTwo {p : ℕ[X]}
    (hreal : (p.map (Nat.castRingHom ℝ)).Splits)
    (h0 : p.coeff 0 = 1) (hpos : ∀ k ≤ p.natDegree, 0 < p.coeff k)
    {a b : ℕ} (hb : b < a)
    (h2 : p.coeff 2 = a.choose 2 + b) :
    p.coeff 3 ≤ a.choose 3 + b.choose 2 := by
  by_cases hd : 3 ≤ p.natDegree
  swap
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hd)]
    exact Nat.zero_le _
  let q := p.map (Nat.castRingHom ℝ)
  have hdeg : q.natDegree = p.natDegree := by
    exact natDegree_map_eq_of_injective (f := Nat.castRingHom ℝ) (Nat.cast_injective (R := ℝ)) p
  refine rank_two hreal ?_ ?_ ?_ (hdeg.symm ▸ hd) hb
    (n := p.coeff 1) (c := p.coeff 3) ?_ ?_ ?_
  · intro k hk
    rw [hdeg] at hk
    simpa using (show (0 : ℝ) < (p.coeff k : ℝ) by exact_mod_cast hpos k hk)
  · simp [h0]
  · have hlead : 1 ≤ p.leadingCoeff := hpos _ le_rfl
    rw [leadingCoeff, hdeg]
    rw [leadingCoeff] at hlead
    simpa using (show (1 : ℝ) ≤ (p.coeff p.natDegree : ℝ) by exact_mod_cast hlead)
  · simp
  · simp [h2]
  · simp

end D5.S3.Combinatorics.BinomialBases.BellSkanderaRankTwo
