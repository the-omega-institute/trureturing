/- GID: D5/S3/Analytic/PhaseClusterRayleigh
   generality: G
   mirror-B: D5/B/S3/Analytic/PhaseClusterRayleigh
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: bound a normalized difference filter on clustered phases -/

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

namespace D5.S3.Analytic.PhaseClusterRayleigh

open Polynomial
open scoped BigOperators

/-- The squared Euclidean length of the coefficient vector of the centered difference filter. -/
theorem coefficient_mass (a : ℂ) (ha : ‖a‖ = 1) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ‖(((X - C a) ^ m : ℂ[X]).coeff k)‖ ^ 2 =
      ((2 * m).choose m : ℝ) := by
  simp only [sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow, norm_mul, norm_pow, norm_neg,
    ha, one_pow, Complex.norm_natCast, one_mul]
  exact_mod_cast Nat.sum_range_choose_sq m

/-- A normalized order-m difference filter gives a quantitative witness for the energy of a
cluster of nodes within chordal radius d of a unit center. -/
theorem cluster_rayleigh_bound {J : Type*} [Fintype J] (q : J → ℂ) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (a : ℂ) (ha : ‖a‖ = 1) (d : ℝ) (hd : ∀ j, ‖q j - a‖ ≤ d) (m : ℕ) :
    (∑ j, w j * ‖(((X - C a) ^ m : ℂ[X]).eval (q j))‖ ^ 2) /
      (∑ k ∈ Finset.range (m + 1), ‖(((X - C a) ^ m : ℂ[X]).coeff k)‖ ^ 2) ≤
    (∑ j, w j) * d ^ (2 * m) / ((2 * m).choose m : ℝ) := by
  rw [coefficient_mass a ha]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hw j)
  simp only [eval_pow, eval_sub, eval_X, eval_C, norm_pow, ← pow_mul]
  rw [Nat.mul_comm m 2]
  exact pow_le_pow_left₀ (norm_nonneg _) (hd j) _

end D5.S3.Analytic.PhaseClusterRayleigh
