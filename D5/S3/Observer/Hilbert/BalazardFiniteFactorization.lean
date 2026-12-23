/- GID: D5/S3/Observer/Hilbert/BalazardFiniteFactorization
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/BalazardFiniteFactorization
   mirror-E: none(waiver:universal-quadratic-inequality)
   anchors: []
   utility: none
   digest: Exact backward recurrence and a finite squared budget control the full Dirichlet Gram energy. -/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! A residual-free finite factorization with both Dirichlet endpoints. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.BalazardFiniteFactorization

open Finset
open scoped BigOperators

private theorem real_gram_bound_of_exact_recurrence (M : ℕ) (e a z : ℕ → ℝ)
    (hzero : z 0 = 0) (hend : z (M + 1) = 0)
    (hrec : ∀ j ∈ range M,
      a (j + 1) + (3 / 5 : ℝ) * a (j + 2) = e (j + 1))
    (hfilter : (3 / 5 : ℝ) *
      (∑ j ∈ range (M + 1), a (j + 1) ^ 2) ≤ 1) :
    (∑ j ∈ range (M + 1), (z (j + 1) - z j) ^ 2) +
        (∑ j ∈ range M, e (j + 1) * z (j + 1)) ^ 2 ≤
      (64 / 15 : ℝ) * ∑ j ∈ range M, z (j + 1) ^ 2 := by
  let Z := ∑ j ∈ range M, z (j + 1) ^ 2
  let D := ∑ j ∈ range (M + 1), (z (j + 1) - z j) ^ 2
  let W := ∑ j ∈ range (M + 1), (z (j + 1) + (3 / 5 : ℝ) * z j) ^ 2
  let E := ∑ j ∈ range M, e (j + 1) * z (j + 1)
  have hnext : (∑ j ∈ range (M + 1), z (j + 1) ^ 2) = Z := by
    simp [sum_range_succ, hend, Z]
  have hprev : (∑ j ∈ range (M + 1), z j ^ 2) = Z := by
    simp [sum_range_succ', hzero, Z]
  have henergy : D + (5 / 3 : ℝ) * W = (64 / 15 : ℝ) * Z := by
    dsimp [D, W]
    calc
      _ = (8 / 3 : ℝ) * (∑ j ∈ range (M + 1), z (j + 1) ^ 2) +
          (8 / 5 : ℝ) * (∑ j ∈ range (M + 1), z j ^ 2) := by
        rw [mul_sum, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hnext, hprev]; ring
  have hshift : (∑ j ∈ range (M + 1), a (j + 1) * z j) =
      ∑ j ∈ range M, a (j + 2) * z (j + 1) := by
    rw [sum_range_succ']
    simp only [hzero, mul_zero, add_zero, Nat.add_assoc]
  have hterminal : (∑ j ∈ range (M + 1), a (j + 1) * z (j + 1)) =
      ∑ j ∈ range M, a (j + 1) * z (j + 1) := by
    rw [sum_range_succ, hend, mul_zero, add_zero]
  have hpair : (∑ j ∈ range (M + 1),
      a (j + 1) * (z (j + 1) + (3 / 5 : ℝ) * z j)) = E := by
    calc
      _ = (∑ j ∈ range (M + 1), a (j + 1) * z (j + 1)) +
          (3 / 5 : ℝ) * ∑ j ∈ range (M + 1), a (j + 1) * z j := by
        simp_rw [mul_add, sum_add_distrib, mul_sum]
        apply congrArg₂ (· + ·) rfl
        apply sum_congr rfl
        intro j _
        ring
      _ = ∑ j ∈ range M,
          (a (j + 1) + (3 / 5 : ℝ) * a (j + 2)) * z (j + 1) := by
        rw [hterminal, hshift, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        ring
      _ = E := by
        apply sum_congr rfl
        intro j hj
        rw [hrec j hj]
  have hcs := sum_mul_sq_le_sq_mul_sq (range (M + 1))
    (fun j => a (j + 1)) (fun j => z (j + 1) + (3 / 5 : ℝ) * z j)
  rw [hpair] at hcs
  have hcoef : (∑ j ∈ range (M + 1), a (j + 1) ^ 2) ≤ 5 / 3 := by
    linarith
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hE : E ^ 2 ≤ (5 / 3 : ℝ) * W :=
    hcs.trans (mul_le_mul_of_nonneg_right hcoef hW0)
  change D + E ^ 2 ≤ (64 / 15 : ℝ) * Z
  linarith

theorem gram_le_sixtyfour_fifteenths_of_recurrence (M : ℕ) (e a : ℕ → ℝ)
    (hrec : ∀ j ∈ range M,
      a (j + 1) + (3 / 5 : ℝ) * a (j + 2) = e (j + 1))
    (hfilter : (3 / 5 : ℝ) *
      (∑ j ∈ range (M + 1), a (j + 1) ^ 2) ≤ 1)
    (z : ℕ → ℂ) (hzero : z 0 = 0) (hend : z (M + 1) = 0) :
    (∑ j ∈ range (M + 1), ‖z (j + 1) - z j‖ ^ 2) +
        ‖∑ j ∈ range M, (e (j + 1) : ℂ) * z (j + 1)‖ ^ 2 ≤
      (64 / 15 : ℝ) * ∑ j ∈ range M, ‖z (j + 1)‖ ^ 2 := by
  have hre := real_gram_bound_of_exact_recurrence M e a (fun j => (z j).re)
    (by simp [hzero]) (by simp [hend]) hrec hfilter
  have him := real_gram_bound_of_exact_recurrence M e a (fun j => (z j).im)
    (by simp [hzero]) (by simp [hend]) hrec hfilter
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    ← sq, sum_add_distrib]
  linarith


end D5.S3.Observer.Hilbert.BalazardFiniteFactorization
