/- GID: D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects
   mirror-E: none(waiver:symbolic-continuant-telescoping)
   anchors: []
   utility: none
   digest: Telescoping interval continuants and their reset-reference coefficient formula. -/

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

/-- Sum over the first selected defect edge and then recur after its two vertices.
The reference term chooses no edge. Iterating enumerates matchings of the interval
edges, with the reference weights reset at each suffix. -/
def resetReference (a b : ℕ → ℝ) (s : ℕ) : (n : ℕ) → ℝ[X]
  | 0 => 1
  | n + 1 => leadingReference a (n + 1) +
      ∑ i : Fin n, X * C (a (i.val + 1) - b (s + i.val + 1)) * leadingReference a i.val *
        resetReference a b (s + i.val + 2) (n - (i.val + 1))
termination_by n => n
decreasing_by omega

/-- The reset-reference sum equals the actual interval continuant for arbitrary real
weights, including the empty interval. -/
theorem intervalContinuant_eq_resetReference (a b : ℕ → ℝ) (s n : ℕ) :
    intervalContinuant b s n = resetReference a b s n := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero => rw [intervalContinuant, resetReference]
    | succ n =>
      rw [intervalContinuant_telescope a b, resetReference]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [ih _ (by omega)]

/-- The constant coefficient receives only the term with no selected edge. -/
theorem coeff_resetReference_succ_zero (a b : ℕ → ℝ) (s n : ℕ) :
    (resetReference a b s (n + 1)).coeff 0 = (leadingReference a (n + 1)).coeff 0 := by
  rw [resetReference, coeff_add, finsetSum_coeff]
  simp only [mul_assoc, coeff_X_mul_zero, sum_const_zero, add_zero]

/-- The coefficient convolution for the first selected edge. Its factor `X` accounts
for the one degree missing from the two factors in the inner antidiagonal sum. -/
theorem coeff_resetReference_succ_succ (a b : ℕ → ℝ) (s n d : ℕ) :
    (resetReference a b s (n + 1)).coeff (d + 1) =
      (leadingReference a (n + 1)).coeff (d + 1) +
        ∑ i : Fin n, (a (i.val + 1) - b (s + i.val + 1)) *
          ∑ pq ∈ antidiagonal d, (leadingReference a i.val).coeff pq.1 *
            (resetReference a b (s + i.val + 2) (n - (i.val + 1))).coeff pq.2 := by
  rw [resetReference, coeff_add, finsetSum_coeff]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, mul_assoc, coeff_X_mul, coeff_C_mul, coeff_mul]

/-- The scalar formula with a supplied table `e` of reference coefficients.
The recursive calls have shorter intervals, so evaluation uses finitely many
real additions and multiplications starting from the entries of `e`. -/
def resetReferenceCoeff (e : ℕ → ℕ → ℝ) (a b : ℕ → ℝ) (s : ℕ) :
    (n : ℕ) → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | n + 1, 0 => e (n + 1) 0
  | n + 1, d + 1 => e (n + 1) (d + 1) +
      ∑ i : Fin n, (a (i.val + 1) - b (s + i.val + 1)) *
        ∑ pq ∈ antidiagonal d, e i.val pq.1 *
          resetReferenceCoeff e a b (s + i.val + 2) (n - (i.val + 1)) pq.2
termination_by n _ => n
decreasing_by omega

private theorem coeff_resetReference_eq (e : ℕ → ℕ → ℝ) (a b : ℕ → ℝ)
    (he : ∀ m d, (leadingReference a m).coeff d = e m d) (s n d : ℕ) :
    (resetReference a b s n).coeff d = resetReferenceCoeff e a b s n d := by
  induction n using Nat.strong_induction_on generalizing s d with
  | h n ih =>
    cases n with
    | zero =>
      rw [resetReference, resetReferenceCoeff, coeff_one]
    | succ n =>
      cases d with
      | zero => rw [coeff_resetReference_succ_zero, resetReferenceCoeff, he]
      | succ d =>
        rw [coeff_resetReference_succ_succ, resetReferenceCoeff, he]
        congr 1
        apply sum_congr rfl
        intro i _
        congr 1
        apply sum_congr rfl
        intro pq _
        rw [he, ih _ (by omega)]

/-- All coefficients of the actual interval continuant are given by the scalar
reset formula when `e` gives the leading reference coefficients. -/
theorem coeff_intervalContinuant_eq_resetReferenceCoeff (e : ℕ → ℕ → ℝ)
    (a b : ℕ → ℝ) (he : ∀ m d, (leadingReference a m).coeff d = e m d) (s n d : ℕ) :
    (intervalContinuant b s n).coeff d = resetReferenceCoeff e a b s n d := by
  rw [intervalContinuant_eq_resetReference a b]
  exact coeff_resetReference_eq e a b he s n d

/-- Coefficient nonnegativity of the reset sum only needs reference positivity
through length `n` and dominance at the edges of the interval and its suffixes. -/
theorem coeff_resetReference_nonneg (a b : ℕ → ℝ) (s n : ℕ)
    (href : ∀ m ≤ n, ∀ d, 0 ≤ (leadingReference a m).coeff d)
    (hdom : ∀ u e : ℕ, s ≤ u → u < e → e < s + n → b e ≤ a (e - u))
    (d : ℕ) : 0 ≤ (resetReference a b s n).coeff d := by
  induction n using Nat.strong_induction_on generalizing s d with
  | h n ih =>
    cases n with
    | zero =>
      rw [resetReference]
      simp only [coeff_one]
      split <;> simp
    | succ n =>
      cases d with
      | zero => rw [coeff_resetReference_succ_zero]; exact href _ le_rfl _
      | succ d =>
        rw [coeff_resetReference_succ_succ]
        apply add_nonneg (href _ le_rfl _)
        apply sum_nonneg
        intro i _
        have hi := i.isLt
        refine mul_nonneg (sub_nonneg.mpr ?_) (sum_nonneg fun pq _ => ?_)
        · have h := hdom s (s + i.val + 1) le_rfl (by omega) (by omega)
          rwa [show s + i.val + 1 - s = i.val + 1 by omega] at h
        · refine mul_nonneg (href _ (by omega) _) (ih _ (by omega) _ ?_ ?_ _)
          · exact fun m hm => href m (by omega)
          · exact fun u e hu hue he => hdom u e (by omega) hue (by omega)

/-- Under the reference hypotheses, every coefficient of the actual continuant is
nonnegative. -/
theorem coeff_intervalContinuant_nonneg (a b : ℕ → ℝ) (s n : ℕ)
    (href : ∀ m ≤ n, ∀ d, 0 ≤ (leadingReference a m).coeff d)
    (hdom : ∀ u e : ℕ, s ≤ u → u < e → e < s + n → b e ≤ a (e - u))
    (d : ℕ) : 0 ≤ (intervalContinuant b s n).coeff d := by
  rw [intervalContinuant_eq_resetReference a b]
  exact coeff_resetReference_nonneg a b s n href hdom d

end
end D5.S3.Combinatorics.Hankel.ContinuousNarayana
