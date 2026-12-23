/- GID: D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects
   mirror-E: none(waiver:symbolic-continuant-telescoping)
   anchors: []
   utility: none
   digest: Telescoping interval continuants against a leading reference. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Interval defects for continuous Narayana minors

Zeng, *Continuous Narayana Interpolations*, arXiv:2610.19548v3, Lemma 2.1
supplies the telescoping step. Iterating it on the suffix gives the interval
factor of the coefficient expansion in §9.
-/

set_option autoImplicit false

open Finset Polynomial
open scoped BigOperators Polynomial

namespace D5.S3.Combinatorics.Hankel.ContinuousNarayana

noncomputable section

/-- The continuant on the half-open interval of vertices `[s, s + n)`. Edge `e`
joins vertices `e - 1` and `e` and has subdiagonal entry `X * C (b e)`. -/
def intervalContinuant (b : ℕ → ℝ) (s : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 => (1 + X) * intervalContinuant b s (n + 1) -
      X * C (b (s + n + 1)) * intervalContinuant b s n

/-- The same continuant expanded from the left, as in a first-row determinant
expansion on the consecutive vertices. -/
theorem intervalContinuant_step_left (b : ℕ → ℝ) (s n : ℕ) :
    intervalContinuant b s (n + 2) = (1 + X) * intervalContinuant b (s + 1) (n + 1) -
      X * C (b (s + 1)) * intervalContinuant b (s + 2) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [intervalContinuant, Nat.add_zero, mul_one]
  | one => simp only [intervalContinuant, mul_one]; ring
  | more n ih₀ ih₁ =>
      rw [intervalContinuant.eq_3 b s (n + 2), ih₁, ih₀,
        intervalContinuant.eq_3 b (s + 1) (n + 1), intervalContinuant.eq_3 b (s + 2) n]
      rw [show s + (n + 2) + 1 = s + 1 + (n + 1) + 1 by omega,
        show s + 2 + n + 1 = s + 1 + (n + 1) + 1 by omega]
      ring

/-- The leading continuant for the reference edge weights. -/
def leadingReference (a : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  intervalContinuant a 0 n

/-- The reference recurrence starts with the weights indexed from vertex zero. -/
theorem leadingReference_step (a : ℕ → ℝ) (n : ℕ) :
    leadingReference a (n + 2) = (1 + X) * leadingReference a (n + 1) -
      X * C (a (n + 1)) * leadingReference a n := by
  simp only [leadingReference, intervalContinuant, Nat.zero_add]

/-- Response to an additive term `f i` at length `i + 2`.
Each term propagates only through the suffix after that edge. -/
private def defectSum (b : ℕ → ℝ) (s : ℕ) (f : ℕ → ℝ[X]) : ℕ → ℝ[X]
  | 0 => 0
  | n + 1 => ∑ i ∈ range n, f i * intervalContinuant b (s + i + 2) (n - (i + 1))

private theorem defectSum_step (b : ℕ → ℝ) (s : ℕ) (f : ℕ → ℝ[X]) (n : ℕ) :
    defectSum b s f (n + 2) = (1 + X) * defectSum b s f (n + 1) -
      X * C (b (s + n + 1)) * defectSum b s f n + f n := by
  cases n with
  | zero => simp [defectSum, intervalContinuant]
  | succ n =>
      simp only [defectSum]
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      simp only [Nat.sub_self, show n + 2 - (n + 1) = 1 by omega, intervalContinuant,
        mul_one]
      have h :
          (∑ i ∈ range n, f i * intervalContinuant b (s + i + 2) (n + 2 - (i + 1))) =
            (1 + X) * (∑ i ∈ range n,
              f i * intervalContinuant b (s + i + 2) (n + 1 - (i + 1))) -
            X * C (b (s + n + 2)) * (∑ i ∈ range n,
              f i * intervalContinuant b (s + i + 2) (n - (i + 1))) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        rw [show n + 2 - (i + 1) = (n - (i + 1)) + 2 by omega, intervalContinuant,
          show n - (i + 1) + 1 = n + 1 - (i + 1) by omega,
          show s + i + 2 + (n - (i + 1)) + 1 = s + n + 2 by omega]
        ring
      rw [h]
      rw [show s + (n + 1) + 1 = s + n + 2 by omega]
      ring

private theorem intervalContinuant_sub_reference (a b : ℕ → ℝ) (s n : ℕ) :
    intervalContinuant b s n - leadingReference a n =
      defectSum b s (fun i => X * C (a (i + 1) - b (s + i + 1)) * leadingReference a i) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [intervalContinuant, leadingReference, defectSum]
  | one => simp [intervalContinuant, leadingReference, defectSum]
  | more n ih₀ ih₁ =>
      rw [defectSum_step, ← ih₀, ← ih₁, intervalContinuant, leadingReference_step, map_sub]
      ring

/-- Zeng's telescoping identity on `[s, s + n + 1)`. The summand at `i` uses
the edge `s + i + 1`, the reference prefix of length `i` and the actual suffix. -/
theorem intervalContinuant_telescope (a b : ℕ → ℝ) (s n : ℕ) :
    intervalContinuant b s (n + 1) = leadingReference a (n + 1) +
      ∑ i : Fin n, X * C (a (i.val + 1) - b (s + i.val + 1)) * leadingReference a i.val *
        intervalContinuant b (s + i.val + 2) (n - (i.val + 1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    X * C (a (i + 1) - b (s + i + 1)) * leadingReference a i *
      intervalContinuant b (s + i + 2) (n - (i + 1)))]
  rw [← sub_eq_iff_eq_add']
  exact intervalContinuant_sub_reference a b s (n + 1)

end

end D5.S3.Combinatorics.Hankel.ContinuousNarayana
