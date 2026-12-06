/- GID: D5/S3/Analytic/Polynomial/DencilThreshold117
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilThreshold117
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dencil's full-interval endpoint comparison and equality cases for odd degrees at least 117. -/

import D5.S3.Analytic.Polynomial.DencilRightCertificate
import D5.S3.Analytic.Polynomial.DencilLeftMiddleBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

/-- For odd degrees at least 117, Dencil's endpoint gap is nonnegative and
vanishes exactly at parameter two or at the left endpoint
(arXiv:2612.04540v1, Conjecture 24.1). -/
theorem endpoint_minimum_of_odd_degree_ge_117 {α x : ℝ} {n : ℕ}
    (hnOdd : Odd n) (hn : 117 ≤ n) (hα : 1 < α) (hα₂ : α ≤ 2)
    (hx : -1 ≤ x) (hx₁ : x ≤ 1) :
    let gap := (Q α n).eval x - (Q α n).eval (-1)
    0 ≤ gap ∧ (gap = 0 ↔ α = 2 ∨ x = -1) := by
  dsimp only
  rcases hα₂.eq_or_lt with rfl | hα₂
  · simp [param_two_endpoint_minimum (by omega : 2 ≤ n) x]
  rcases hx.eq_or_lt with h | hx
  · subst x
    simp
  have hgap : 0 < (Q α n).eval x - (Q α n).eval (-1) := by
    rcases le_total x (3 / 4) with hleft | hright
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
      have hkOdd : Odd k := by
        obtain ⟨j, hj⟩ := hnOdd
        exact ⟨j - 1, by omega⟩
      have hshift : 1 + (α - 1) = α := by ring
      apply sub_pos.mpr
      simpa only [hshift] using
        (endpoint_minimum_left_middle_of_odd_degree_ge_117 (t := α - 1)
          (by linarith) (by linarith) (by omega : 115 ≤ k) hkOdd hx.le hleft).2.1 hx
    · have hmargin := Q_sub_eval_neg_one_ge_cent_of_partial hα hα₂ (by omega : 2 ≤ n)
        (fun i hi _ => chebyshevPartial_ge_right_of_cap hi hright hx₁
          (fun hi' _ => chebyshevPartial_ge_right_finite hi hi' hright hx₁))
      have hbeta : 0 < beta α n 2 :=
        (coeff_pos hα hα₂ (by decide : 2 ≤ 3) (by omega : 3 ≤ n)).trans_le
          (coeff_le_beta hα hα₂ (by decide : 1 ≤ 2) (by omega : 2 < n))
      have hweight : 0 < lagWeight α n 2 := by
        unfold lagWeight
        positivity
      exact (mul_pos (by norm_num) hweight).trans_le hmargin
  exact ⟨hgap.le, by simp [hgap.ne', hα₂.ne, hx.ne']⟩

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
