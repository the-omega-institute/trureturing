/- GID: D5/S3/Analytic/GoldenTomography/ErasedSecondPronyMoment
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/ErasedSecondPronyMoment
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Bounded positive Prony data have a sharp range for one erased second moment. -/

import D5.S3.Analytic.GoldenTomography.FinitePronyHankelReconstruction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.GoldenTomography.ErasedSecondPronyMoment

open Finset
open D5.S3.Analytic.GoldenTomography.FinitePronyHankelReconstruction

/-- Under a positive squared pole cap, knowledge of the mass, zero odd moments and a
positive fourth moment gives a sharp range for the second moment. The construction
in the reverse direction uses at most three active poles. -/
theorem erased_second_moment_iff {R M Q X : ℝ} (hR : 0 < R) (hQ : 0 < Q) :
    (∃ (n : ℕ) (t w : Fin n → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∀ j, t j ^ 2 ≤ R) ∧
        pronyMoment t w 0 = M ∧ pronyMoment t w 1 = 0 ∧
        pronyMoment t w 2 = X ∧ pronyMoment t w 3 = 0 ∧ pronyMoment t w 4 = Q) ↔
      let lower := Q / R
      lower ≤ X ∧ X ^ 2 ≤ M * Q := by
  dsimp only
  constructor
  · rintro ⟨n, t, w, hw, ht, h0, _, h2, _, h4⟩
    simp only [pronyMoment, pow_zero, mul_one] at h0
    unfold pronyMoment at h2 h4
    constructor
    · apply (div_le_iff₀ hR).2
      rw [mul_comm X R, ← h2, ← h4, mul_sum]
      exact sum_le_sum fun j _ => by
        calc
          w j * t j ^ 4 = (w j * t j ^ 2) * t j ^ 2 := by ring
          _ ≤ (w j * t j ^ 2) * R :=
            mul_le_mul_of_nonneg_left (ht j) (mul_nonneg (hw j) (sq_nonneg _))
          _ = R * (w j * t j ^ 2) := by ring
    · rw [← h2, ← h0, ← h4]
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      · exact fun j _ => hw j
      · exact fun j _ => mul_nonneg (hw j) (by positivity)
      · intro j _
        apply le_of_eq
        ring
  · rintro ⟨hl, hu⟩
    have hX : 0 < X := (div_pos hQ hR).trans_le hl
    let a : ℝ := Real.sqrt (Q / X)
    let b : ℝ := X ^ 2 / (2 * Q)
    let c : ℝ := M - 2 * b
    have ha : a ^ 2 = Q / X := Real.sq_sqrt (div_nonneg hQ.le hX.le)
    have haR : a ^ 2 ≤ R := by
      rw [ha]
      exact (div_le_iff₀ hX).2 (by simpa [mul_comm] using (div_le_iff₀ hR).1 hl)
    have hb : 0 ≤ b := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hQ.le)
    have hc : 0 ≤ c := by
      have hct : 2 * b = X ^ 2 / Q := by
        dsimp [b]
        field_simp [hQ.ne'] <;> ring
      rw [show c = M - 2 * b from rfl, hct]
      exact sub_nonneg.mpr ((div_le_iff₀ hQ).2 hu)
    have hsecond : 2 * b * a ^ 2 = X := by
      rw [ha]
      dsimp [b]
      field_simp [hQ.ne', hX.ne'] <;> ring
    have hfourth : 2 * b * a ^ 4 = Q := by
      calc
        2 * b * a ^ 4 = (2 * b * a ^ 2) * a ^ 2 := by ring
        _ = Q := by
          rw [hsecond, ha]
          field_simp [hX.ne']
    refine ⟨3, ![-a, 0, a], ![b, c, b], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp [hb, hc]
    · intro j
      fin_cases j <;> simp [neg_sq, haR, hR.le]
    · simp [pronyMoment, Fin.sum_univ_succ, c] <;> ring
    · simp [pronyMoment, Fin.sum_univ_succ] <;> ring
    · simp [pronyMoment, Fin.sum_univ_succ]
      linear_combination hsecond
    · simp [pronyMoment, Fin.sum_univ_succ] <;> ring
    · simp [pronyMoment, Fin.sum_univ_succ]
      linear_combination hfourth

end D5.S3.Analytic.GoldenTomography.ErasedSecondPronyMoment
