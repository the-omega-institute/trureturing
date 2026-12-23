/- GID: D5/S3/Analytic/Polynomial/DencilThreshold113
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilThreshold113
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dencil's quantitative full-interval endpoint comparison for odd degrees at least 113. -/

import D5.S3.Analytic.Polynomial.DencilRightCertificate
import D5.S3.Analytic.Polynomial.DencilLeftMiddle113
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Polynomial

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

private theorem proportional_margin_le_second_lag_cent_of_degree_ge_113 {α x : ℝ} {n : ℕ}
    (hα : 1 < α) (hα₂ : α < 2) (hn : 113 ≤ n) (hx : -1 ≤ x) (hx₁ : x ≤ 1) :
    normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (1222 / 1567875) ≤
      lagWeight α n 2 / 100 := by
  exact proportional_margin_le_second_lag_cent_of_margin hα hα₂ (by omega : 11 ≤ n) hx hx₁
    (by norm_num)

/-- For odd degrees at least 113, Dencil's endpoint gap has a proportional
lower bound and vanishes exactly at parameter two or at the left endpoint
(arXiv:2612.04540v1, Conjecture 24.1). -/
public theorem endpoint_minimum_of_odd_degree_ge_113 {α x : ℝ} {n : ℕ}
    (hnOdd : Odd n) (hn : 113 ≤ n) (hα : 1 < α) (hα₂ : α ≤ 2)
    (hx : -1 ≤ x) (hx₁ : x ≤ 1) :
    let gap := (Q α n).eval x - (Q α n).eval (-1)
    0 ≤ gap ∧ (gap = 0 ↔ α = 2 ∨ x = -1) ∧
      normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (1222 / 1567875) ≤ gap := by
  dsimp only
  rcases hα₂.eq_or_lt with rfl | hα₂
  · simp [param_two_endpoint_minimum (by omega : 2 ≤ n) x]
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hmargin : normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (1222 / 1567875) ≤
      (Q α n).eval x - (Q α n).eval (-1) := by
    rcases le_total (3 / 4) x with hright | hleft
    · have hcent := Q_sub_eval_neg_one_ge_cent_of_partial hα hα₂ (by omega : 2 ≤ n)
        (fun i hi _ => chebyshevPartial_ge_right_of_cap hi hright hx₁
          (fun hi' _ => chebyshevPartial_ge_right_finite hi hi' hright hx₁))
      have hlag := proportional_margin_le_second_lag_cent_of_degree_ge_113 hα hα₂ hn hx.le hx₁
      linarith only [hcent, hlag]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
      have hkOdd : Odd k := by
        obtain ⟨j, hj⟩ := hnOdd
        exact ⟨j - 1, by omega⟩
      have h := (endpoint_minimum_left_middle_of_odd_degree_ge_113 (t := α - 1)
        (by linarith) (by linarith) (by omega : 111 ≤ k) hkOdd hx.le hleft).2.2
      simpa only [show 1 + (α - 1) = α by ring, show 1 - (α - 1) = 2 - α by ring] using h
  have hA : 0 < normalizer α n := by
    have hnR : (113 : ℝ) ≤ n := by exact_mod_cast hn
    unfold normalizer
    exact div_pos (by positivity) (by linarith)
  have hξ : 0 < x + 1 := by linarith
  have hgap := (by positivity : 0 <
    normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (1222 / 1567875)).trans_le hmargin
  exact ⟨hgap.le, by simp [hgap.ne', hα₂.ne, hx.ne'], hmargin⟩

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
