/- GID: D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA235270DiagonalMinimality
   generality: I
   mirror-B: D5/B/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA235270DiagonalMinimality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational annihilator ideal of the positive-index A235270 diagonal. -/

import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235270DiagonalRecurrence
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Cofactor projections detect every block of the rational diagonal recurrence. -/

namespace D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235270DiagonalMinimality

open HardinA235280A235310Alphabet (C Grid Low count_eq)
open HardinA235270DiagonalRecurrence (a235270_order11 squareSequence_expansion)
open Polynomial hiding C
open scoped BigOperators

noncomputable section

/-- Twice the sum-three square count, with index zero corresponding to OEIS index one. -/
def diagonal (n : ℕ) : ℚ :=
  (2 * Nat.card {a : Grid 3 (n + 1) (n + 1) // Low 3 a} : ℕ)

/-- The six factors of the proposed rational annihilator. -/
def diagonalPolynomial : ℚ[X] :=
  (X - 1) * (X ^ 2 - 2) * (X ^ 2 - 3) * (X ^ 2 - 4) * (X ^ 2 - 6) * (X ^ 2 - 8)

private theorem diagonal_eq_count (n : ℕ) : diagonal n = (C 4 5 (n + 1) (n + 1) : ℚ) := by
  unfold diagonal
  exact_mod_cast (count_eq 4 3 (n + 1) (n + 1) (by decide) (by omega) (by omega)).symm

private def shift : Module.End ℚ (ℕ → ℚ) :=
  LinearMap.funLeft ℚ ℚ (fun n : ℕ => n + 1)

private abbrev act : ℚ[X] →ₐ[ℚ] Module.End ℚ (ℕ → ℚ) := aeval shift

private theorem shift_pow_apply (f : ℕ → ℚ) (n k : ℕ) :
    (shift ^ k) f n = f (n + k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    rfl

private theorem act_term (a : ℚ) (k : ℕ) (f : ℕ → ℚ) (n : ℕ) :
    act (Polynomial.C a * X ^ k) f n = a * f (n + k) := by
  rw [map_mul, Module.End.mul_apply, aeval_C, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, map_pow, aeval_X,
    shift_pow_apply, smul_eq_mul]

private theorem act_apply (Q : ℚ[X]) (f : ℕ → ℚ) (n : ℕ) :
    act Q f n = ∑ j ∈ Q.support, Q.coeff j * f (n + j) := by
  rw [aeval_def, eval₂_eq_sum]
  simp only [Polynomial.sum_def, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [map_mul, aeval_C, map_pow, aeval_X] using act_term (Q.coeff j) j f n

private def factor (k : ℕ) (r : ℚ) : ℚ[X] := X ^ k - Polynomial.C r

private theorem act_factor (k : ℕ) (r : ℚ) (f : ℕ → ℚ) (n : ℕ) :
    act (factor k r) f n = f (n + k) - r * f n := by
  rw [factor, map_sub, LinearMap.sub_apply, Pi.sub_apply, map_pow, aeval_X,
    shift_pow_apply, aeval_C, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul]

private theorem diagonal_annihilated : act diagonalPolynomial diagonal = 0 := by
  have expand : diagonalPolynomial =
      X ^ 11 - (Polynomial.C 1 * X ^ 10 + Polynomial.C 23 * X ^ 9 +
        Polynomial.C (-23) * X ^ 8 + Polynomial.C (-200) * X ^ 7 +
        Polynomial.C 200 * X ^ 6 + Polynomial.C 820 * X ^ 5 +
        Polynomial.C (-820) * X ^ 4 + Polynomial.C (-1584) * X ^ 3 +
        Polynomial.C 1584 * X ^ 2 + Polynomial.C 1152 * X ^ 1 +
        Polynomial.C (-1152) * X ^ 0) := by
    simp only [diagonalPolynomial, Polynomial.C_1, Polynomial.C_ofNat, map_neg]
    ring
  funext n
  rw [expand]
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    Pi.sub_apply, Pi.add_apply, Pi.zero_apply, act_term, map_pow, aeval_X,
    shift_pow_apply, Nat.add_zero, diagonal_eq_count, Nat.add_assoc]
  have h := congrArg (fun x : ℤ => (x : ℚ)) (a235270_order11 (n + 1) (by omega))
  push_cast at h
  simp only [Nat.add_assoc] at h
  linarith only [h]

private def block : Fin 6 → ℚ[X] :=
  ![factor 1 1, factor 2 2, factor 2 3, factor 2 4, factor 2 6, factor 2 8]

private theorem polynomial_eq_prod : diagonalPolynomial = ∏ i, block i := by
  simp [diagonalPolynomial, block, factor, Fin.prod_univ_succ, Polynomial.C_ofNat, mul_assoc]

private theorem block_monic (i : Fin 6) : (block i).Monic := by
  fin_cases i <;> exact monic_X_pow_sub_C _ (by decide)

private def radicand : Fin 5 → ℚ := ![2, 3, 4, 6, 8]

private theorem quadratic_block (i : Fin 5) : block i.succ = factor 2 (radicand i) := by
  fin_cases i <;> rfl

private theorem block_coprime : Pairwise (fun i j => IsCoprime (block i) (block j)) := by
  have linear (r : ℚ) (hr : r ≠ 1) : IsCoprime (factor 1 1) (factor 2 r) := by
    let u : ℚ[X] := Polynomial.C ((1 - r)⁻¹)
    refine ⟨-(u * (X + 1)), u, ?_⟩
    calc
      _ = u * Polynomial.C (1 - r) := by simp [factor, map_sub]; ring
      _ = 1 := by
        dsimp only [u]
        rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hr.symm), map_one]
  have quadratic (r s : ℚ) (hrs : r ≠ s) : IsCoprime (factor 2 r) (factor 2 s) := by
    let u : ℚ[X] := Polynomial.C ((s - r)⁻¹)
    refine ⟨u, -u, ?_⟩
    calc
      _ = u * Polynomial.C (s - r) := by simp [factor, map_sub]; ring
      _ = 1 := by
        dsimp only [u]
        rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hrs.symm), map_one]
  have notOne : ∀ i : Fin 5, radicand i ≠ 1 := by decide +kernel
  have distinct : ∀ i j : Fin 5, i ≠ j → radicand i ≠ radicand j := by decide +kernel
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j =>
      rw [quadratic_block]
      exact linear _ (notOne j)
  | succ i =>
    rw [quadratic_block]
    cases j using Fin.cases with
    | zero => exact (linear _ (notOne i)).symm
    | succ j =>
      rw [quadratic_block]
      exact quadratic _ _ (distinct i j (fun h => hij (congrArg Fin.succ h)))

private def linearCofactor : ℚ[X] :=
  factor 2 2 * factor 2 3 * factor 2 4 * factor 2 6 * factor 2 8

private def quadraticCofactor (a b c d : ℚ) : ℚ[X] :=
  factor 1 1 * factor 2 a * factor 2 b * factor 2 c * factor 2 d

private def cofactor : Fin 6 → ℚ[X] :=
  ![linearCofactor, quadraticCofactor 3 4 6 8, quadraticCofactor 2 4 6 8,
    quadraticCofactor 2 3 6 8, quadraticCofactor 2 3 4 8, quadraticCofactor 2 3 4 6]

private theorem block_mul_cofactor (i : Fin 6) : block i * cofactor i = diagonalPolynomial := by
  fin_cases i <;>
    simp only [block, cofactor, linearCofactor, quadraticCofactor, factor, diagonalPolynomial,
      Matrix.cons_val_zero', Matrix.cons_val_succ', pow_one,
      Polynomial.C_1, Polynomial.C_ofNat] <;> ac_rfl

private def projected (i : Fin 6) : ℕ → ℚ := act (cofactor i) diagonal

private theorem act_mul_vanishes {Q : ℚ[X]} {f : ℕ → ℚ} (h : act Q f = 0) (R : ℚ[X]) :
    act (R * Q) f = 0 := by
  rw [map_mul, Module.End.mul_apply, h, map_zero]

private theorem projected_block_vanishes (i : Fin 6) : act (block i) (projected i) = 0 := by
  rw [projected, ← Module.End.mul_apply, ← map_mul, block_mul_cofactor]
  exact diagonal_annihilated

private theorem projected_remainder_vanishes {Q : ℚ[X]} (hQ : act Q diagonal = 0) (i : Fin 6) :
    act (Q %ₘ block i) (projected i) = 0 := by
  have vanish : act Q (projected i) = 0 := by
    rw [projected, ← Module.End.mul_apply, ← map_mul, mul_comm Q]
    exact act_mul_vanishes hQ (cofactor i)
  rw [modByMonic_eq_sub_mul_div, mul_comm (block i)]
  simp only [map_sub, LinearMap.sub_apply, vanish,
    act_mul_vanishes (projected_block_vanishes i), sub_zero]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem every_block_dvd {Q : ℚ[X]} (hQ : act Q diagonal = 0) (i : Fin 6) :
    block i ∣ Q := by
  -- Each seed evaluates the finite profile expansion in the kernel.
  have diagonal_seed (n : ℕ) (hn : n < 11) :
      diagonal n = (([40, 208, 632, 2344, 6232, 20440, 51800, 160888, 401560,
        1215928, 3032792] : List ℕ).getD n 0 : ℚ) := by
    rw [diagonal_eq_count]
    suffices (C 4 5 (n + 1) (n + 1) : ℤ) =
        (([40, 208, 632, 2344, 6232, 20440, 51800, 160888, 401560,
          1215928, 3032792] : List ℕ).getD n 0 : ℤ) by exact_mod_cast this
    have expand := congrFun squareSequence_expansion n
    change (C 4 5 (n + 1) (n + 1) : ℤ) = _ at expand
    rw [expand]
    interval_cases n <;> decide +kernel

  have projected_linear : projected 0 0 = 1680 := by
    simp only [projected, cofactor, Matrix.cons_val_zero, linearCofactor, map_mul,
      Module.End.mul_apply, act_factor]
    simp (disch := decide) only [diagonal_seed]
    norm_num [List.getD]

  have projected_determinant (i : Fin 5) :
      radicand i * projected i.succ 0 ^ 2 - projected i.succ 1 ^ 2 ≠ 0 := by
    fin_cases i <;>
      simp only [radicand, projected, cofactor, Fin.succ_mk, Matrix.cons_val_zero',
        Matrix.cons_val_succ', quadraticCofactor, map_mul, Module.End.mul_apply, act_factor] <;>
      simp (disch := decide) only [diagonal_seed] <;>
      norm_num [List.getD]

  have linear_dvd : block 0 ∣ Q := by
    have h := projected_remainder_vanishes hQ 0
    have hblock : block 0 = X - Polynomial.C (1 : ℚ) := by
      change factor 1 1 = _
      simp only [factor, pow_one]
    rw [hblock, modByMonic_X_sub_C_eq_C_eval] at h
    have h0 := congrFun h 0
    have hc : act (Polynomial.C (Q.eval 1)) (projected 0) 0 = Q.eval 1 * projected 0 0 := by
      simpa only [pow_zero, mul_one, Nat.add_zero] using act_term (Q.eval 1) 0 (projected 0) 0
    rw [hc, projected_linear, Pi.zero_apply] at h0
    have hz : Q.eval 1 = 0 := (mul_eq_zero.mp h0).resolve_right (by norm_num)
    rw [hblock]
    exact dvd_iff_isRoot.mpr hz

  have quadratic_dvd (i : Fin 5) :
      block i.succ ∣ Q := by
    let R := Q %ₘ block i.succ
    let g := projected i.succ
    have monic := block_monic i.succ
    have degree : (block i.succ).natDegree = 2 := by
      rw [quadratic_block, factor, natDegree_X_pow_sub_C]
    have hne : block i.succ ≠ 1 := by
      intro h
      rw [h, natDegree_one] at degree
      contradiction
    have hdeg : R.natDegree < 2 := degree ▸ natDegree_modByMonic_lt Q monic hne
    let a := R.coeff 0
    let b := R.coeff 1
    have hr : R = Polynomial.C a * X ^ 0 + Polynomial.C b * X ^ 1 := by
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using
        R.as_sum_range_C_mul_X_pow' hdeg
    have vanish := projected_remainder_vanishes hQ i.succ
    change act R g = 0 at vanish
    have eq0 := congrFun vanish 0
    have eq1 := congrFun vanish 1
    simp only [hr, map_add, LinearMap.add_apply, Pi.add_apply, act_term, Pi.zero_apply,
      Nat.reduceAdd] at eq0 eq1
    have step := congrFun (projected_block_vanishes i.succ) 0
    rw [quadratic_block, act_factor] at step
    change g 2 - radicand i * g 0 = 0 at step
    change a * g 0 + b * g 1 = 0 at eq0
    change a * g 1 + b * g 2 = 0 at eq1
    rw [sub_eq_zero.mp step] at eq1
    have hbprod : b * (radicand i * g 0 ^ 2 - g 1 ^ 2) = 0 := by
      linear_combination g 0 * eq1 - g 1 * eq0
    have hb : b = 0 := (mul_eq_zero.mp hbprod).resolve_right (projected_determinant i)
    have ha0 : a * g 0 = 0 := by simpa [hb] using eq0
    have ha1 : a * g 1 = 0 := by simpa [hb] using eq1
    have ha : a = 0 := by
      by_contra h
      have z0 := (mul_eq_zero.mp ha0).resolve_left h
      have z1 := (mul_eq_zero.mp ha1).resolve_left h
      exact projected_determinant i (by change radicand i * g 0 ^ 2 - g 1 ^ 2 = 0; simp [z0, z1])
    apply (modByMonic_eq_zero_iff_dvd monic).mp
    change R = 0
    rw [hr, ha, hb]
    simp

  cases i using Fin.cases with
  | zero => exact linear_dvd
  | succ i => exact quadratic_dvd i

/-- Annihilation of the positive-index diagonal is equivalent to divisibility by the
monic polynomial of degree eleven. -/
theorem a235270_annihilates_iff_dvd :
    diagonalPolynomial.Monic ∧ diagonalPolynomial.natDegree = 11 ∧
      ∀ Q : ℚ[X], (∀ n : ℕ, ∑ j ∈ Q.support, Q.coeff j * diagonal (n + j) = 0) ↔
        diagonalPolynomial ∣ Q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [polynomial_eq_prod]
    exact monic_prod_of_monic _ _ (fun i _ => block_monic i)
  · rw [polynomial_eq_prod, natDegree_prod_of_monic Finset.univ block (fun i _ => block_monic i)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, block, Matrix.cons_val_zero,
      Matrix.cons_val_succ, factor, natDegree_X_pow_sub_C]
    decide
  · intro Q
    simp only [← act_apply]
    constructor
    · intro h
      have hQ : act Q diagonal = 0 := funext h
      rw [polynomial_eq_prod]
      apply Fintype.prod_dvd_of_coprime block_coprime
      exact every_block_dvd hQ
    · rintro ⟨R, rfl⟩ n
      rw [mul_comm diagonalPolynomial, act_mul_vanishes diagonal_annihilated]
      rfl

end
end D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235270DiagonalMinimality
