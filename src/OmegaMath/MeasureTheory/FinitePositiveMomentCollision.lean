import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

/-!
Omega original.

# Equal-order collisions of positive finite moment sequences

Split a normalized binomial distribution on a grid into its odd and even nodes.
The difference of their moment sequences is a finite difference, so it first
appears at the grid's order. Each half has the same number of atoms.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Omega.MeasureTheory.FinitePositiveMomentCollision

open Finset
open scoped BigOperators

private theorem sum_range_pairs (f : ℕ → ℚ) (m : ℕ) :
    (∑ j ∈ range (2 * m), f j) =
      (∑ i ∈ range m, f (2 * i)) + (∑ i ∈ range m, f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

/-- Two disjoint probability grids of size $m+1$ agree through degree $2m$.
Their moment gap at degree $2m+1$ is the factorial times the corresponding step
power, divided by the mass of one binomial parity class. -/
theorem exists_positive_moment_collision (m : ℕ) {h : ℚ}
    (hh : 0 < h) (hcap : (↑(2 * m + 1 : ℕ) : ℚ) * h < 1) :
    ∃ x y u v : Fin (m + 1) → ℚ,
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i j, x i ≠ y j) ∧
      (∀ i, x i ∈ Set.Ico (0 : ℚ) 1 ∧ y i ∈ Set.Ico (0 : ℚ) 1) ∧
      (∀ i, 0 < u i ∧ 0 < v i) ∧ (∑ i, u i) = 1 ∧ (∑ i, v i) = 1 ∧
      (∀ k < 2 * m + 1, (∑ i, u i * x i ^ k) = ∑ i, v i * y i ^ k) ∧
      (∑ i, v i * y i ^ (2 * m + 1)) - (∑ i, u i * x i ^ (2 * m + 1)) =
        (↑(2 * m + 1).factorial : ℚ) * h ^ (2 * m + 1) / 2 ^ (2 * m) := by
  let n := 2 * m + 1
  let mass : ℚ := 2 ^ (2 * m)
  let x : Fin (m + 1) → ℚ := fun i => (↑(2 * (i : ℕ) : ℕ) : ℚ) * h
  let y : Fin (m + 1) → ℚ := fun i => (↑(2 * (i : ℕ) + 1 : ℕ) : ℚ) * h
  let u : Fin (m + 1) → ℚ := fun i => (↑(n.choose (2 * (i : ℕ))) : ℚ) / mass
  let v : Fin (m + 1) → ℚ := fun i => (↑(n.choose (2 * (i : ℕ) + 1)) : ℚ) / mass
  have hm : 0 < mass := by dsimp [mass]; positivity
  have hx (j : ℕ) (hj : j ≤ n) : (j : ℚ) * h ∈ Set.Ico (0 : ℚ) 1 := by
    exact ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le).trans_lt hcap⟩
  have hweight (j : ℕ) (hj : j ≤ n) : 0 < (↑(n.choose j) : ℚ) / mass :=
    div_pos (by exact_mod_cast Nat.choose_pos hj) hm
  have hindex {i j : ℕ} (heq : (i : ℚ) * h = (j : ℚ) * h) : i = j := by
    exact_mod_cast mul_right_cancel₀ hh.ne' heq
  have hgap (k : ℕ) (hk : k ≤ n) :
      (∑ i, v i * y i ^ k) - (∑ i, u i * x i ^ k) =
        (if k = n then (↑n.factorial : ℚ) else 0) * h ^ k / mass := by
    let a : ℕ → ℚ := fun j => (↑(n.choose j) : ℚ) * (j : ℚ) ^ k
    let s : ℕ → ℚ := fun j => (-1 : ℚ) ^ (n - j) * a j
    have hdiff : (∑ j ∈ range (n + 1), s j) = if k = n then (↑n.factorial : ℚ) else 0 := by
      have hd : (fwdDiff (1 : ℚ))^[n] (fun t : ℚ => t ^ k) 0 =
          if k = n then (↑n.factorial : ℚ) else 0 := by
        rcases lt_or_eq_of_le hk with hlt | rfl
        · rw [fwdDiff_iter_pow_eq_zero_of_lt hlt, ite_eq_right hlt.ne]
          rfl
        · simpa using congrFun (fwdDiff_iter_eq_factorial (R := ℚ) (n := n)) 0
      rw [fwdDiff_iter_eq_sum_shift] at hd
      simpa [s, a, zsmul_eq_mul, nsmul_eq_mul, mul_assoc] using hd
    have hpairs : (∑ j ∈ range (n + 1), s j) =
        (∑ i ∈ range (m + 1), a (2 * i + 1)) - (∑ i ∈ range (m + 1), a (2 * i)) := by
      rw [show n + 1 = 2 * (m + 1) by dsimp [n]; omega, sum_range_pairs]
      have heven : (∑ i ∈ range (m + 1), s (2 * i)) =
          -(∑ i ∈ range (m + 1), a (2 * i)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        have hsign : Odd (n - 2 * i) := Nat.odd_iff.mpr (by dsimp [n]; omega)
        simp [s, hsign.neg_one_pow]
      have hodd : (∑ i ∈ range (m + 1), s (2 * i + 1)) =
          ∑ i ∈ range (m + 1), a (2 * i + 1) := by
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.mp hi
        have hsign : Even (n - (2 * i + 1)) := by
          refine ⟨m - i, ?_⟩
          dsimp [n]
          omega
        simp [s, hsign.neg_one_pow]
      rw [heven, hodd, sub_eq_add_neg, add_comm]
    have heven : (∑ i, u i * x i ^ k) =
        (∑ i ∈ range (m + 1), a (2 * i)) * (h ^ k / mass) := by
      dsimp [u, x]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        ((n.choose (2 * i) : ℚ) / mass) * ((↑(2 * i) : ℚ) * h) ^ k), sum_mul]
      refine sum_congr rfl fun i _ => ?_
      dsimp [a]
      rw [mul_pow]
      ring
    have hodd : (∑ i, v i * y i ^ k) =
        (∑ i ∈ range (m + 1), a (2 * i + 1)) * (h ^ k / mass) := by
      dsimp [v, y]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        ((n.choose (2 * i + 1) : ℚ) / mass) * ((↑(2 * i + 1) : ℚ) * h) ^ k), sum_mul]
      refine sum_congr rfl fun i _ => ?_
      dsimp [a]
      rw [mul_pow]
      ring
    rw [heven, hodd, ← sub_mul, ← hpairs, hdiff, mul_div_assoc]
  have heq : (∑ i, u i) = ∑ i, v i := by
    have hz := hgap 0 (by omega)
    have hn0 : 0 ≠ n := by dsimp [n]; omega
    exact (sub_eq_zero.mp (by simpa [hn0] using hz)).symm
  have hsum : (∑ i, u i) + (∑ i, v i) = 2 := by
    have htotal : (∑ j ∈ range (n + 1), (↑(n.choose j) : ℚ) / mass) = 2 := by
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul]
      have hc : (∑ j ∈ range (n + 1), (↑(n.choose j) : ℚ)) = 2 ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hc, ← div_eq_mul_inv]
      change (2 : ℚ) ^ (2 * m + 1) / 2 ^ (2 * m) = 2
      rw [pow_succ, mul_comm]
      exact mul_div_cancel_right₀ _ hm.ne'
    rw [show n + 1 = 2 * (m + 1) by dsimp [n]; omega, sum_range_pairs] at htotal
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => (↑(n.choose (2 * i)) : ℚ) / mass),
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (↑(n.choose (2 * i + 1)) : ℚ) / mass)] at htotal
    exact htotal
  refine ⟨x, y, u, v, ?_, ?_, ?_, ?_, ?_, by linarith, by linarith, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have he := hindex hij
    omega
  · intro i j hij
    apply Fin.ext
    have he := hindex hij
    omega
  · intro i j hij
    have he := hindex hij
    omega
  · intro i
    exact ⟨hx _ (by dsimp [n]; omega), hx _ (by dsimp [n]; omega)⟩
  · intro i
    exact ⟨hweight _ (by dsimp [n]; omega), hweight _ (by dsimp [n]; omega)⟩
  · intro k hk
    have hneq : k ≠ n := hk.ne
    exact (sub_eq_zero.mp (by simpa [hneq] using hgap k hk.le)).symm
  · simpa [n, mass] using hgap n le_rfl

end Omega.MeasureTheory.FinitePositiveMomentCollision
