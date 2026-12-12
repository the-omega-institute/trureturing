/- GID: D5/S3/Analytic/Polynomial/DencilThreshold77
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilThreshold77
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dencil's quantitative full-interval endpoint comparison for odd degrees at least 77. -/

import D5.S3.Analytic.Polynomial.DencilRightCertificate
import D5.S3.Analytic.Polynomial.DencilLeftMiddle77
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Polynomial

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

/-- For odd degrees at least 61, the Dencil endpoint gap has a proportional
lower bound and vanishes exactly at parameter two or at the left endpoint
(arXiv:2612.04540v1, Conjecture 24.1). -/
theorem endpoint_minimum_of_odd_degree_ge_61 {α x : ℝ} {n : ℕ}
    (hnOdd : Odd n) (hn : 61 ≤ n) (hα : 1 < α) (hα₂ : α ≤ 2)
    (hx : -1 ≤ x) (hx₁ : x ≤ 1) :
    let gap := (Q α n).eval x - (Q α n).eval (-1)
    0 ≤ gap ∧ (gap = 0 ↔ α = 2 ∨ x = -1) ∧
      normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (1 / 10000) ≤ gap := by
  dsimp only
  rcases hα₂.eq_or_lt with rfl | hα₂
  · simp [param_two_endpoint_minimum (by omega : 2 ≤ n) x]
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hmargin : normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (1 / 10000) ≤
      (Q α n).eval x - (Q α n).eval (-1) := by
    rcases le_total (3 / 4) x with hright | hleft
    · have hcent := Q_sub_eval_neg_one_ge_cent_of_partial hα hα₂ (by omega : 2 ≤ n)
        (fun i hi _ => chebyshevPartial_ge_right_of_cap hi hright hx₁
          (fun hi' _ => chebyshevPartial_ge_right_finite hi hi' hright hx₁))
      have hlag := proportional_margin_le_second_lag_cent_of_margin hα hα₂ (by omega : 11 ≤ n)
        hx.le hx₁ (c := 1 / 10000) (by norm_num)
      linarith only [hcent, hlag]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
      have hk : 59 ≤ k := by omega
      have hkOdd : Odd k := by
        obtain ⟨j, hj⟩ := hnOdd
        exact ⟨j - 1, by omega⟩
      have ht : 0 < α - 1 := by linarith
      have ht₁ : α - 1 < 1 := by linarith
      have h := (endpoint_minimum_left_middle_from_61 ht ht₁ hk hkOdd hx.le hleft).2.2
      simpa only [show 1 + (α - 1) = α by ring, show 1 - (α - 1) = 2 - α by ring] using h
  have hA : 0 < normalizer α n := by
    have hnR : (61 : ℝ) ≤ n := by exact_mod_cast hn
    unfold normalizer
    exact div_pos (by positivity) (by linarith)
  have hξ : 0 < x + 1 := by linarith
  have hgap := (by positivity : 0 <
    normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (1 / 10000)).trans_le hmargin
  exact ⟨hgap.le, by simp [hgap.ne', hα₂.ne, hx.ne'], hmargin⟩

/-- The proportional endpoint gap for odd degrees at least 67. -/
theorem endpoint_minimum_of_odd_degree_ge_67 {α x : ℝ} {n : ℕ}
    (hnOdd : Odd n) (hn : 67 ≤ n) (hα : 1 < α) (hα₂ : α ≤ 2)
    (hx : -1 ≤ x) (hx₁ : x ≤ 1) :
    let gap := (Q α n).eval x - (Q α n).eval (-1)
    0 ≤ gap ∧ (gap = 0 ↔ α = 2 ∨ x = -1) ∧
      normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (1 / 10000) ≤ gap :=
  endpoint_minimum_of_odd_degree_ge_61 hnOdd (by omega) hα hα₂ hx hx₁

/-- For odd degrees at least 77 the endpoint gap has a proportional lower bound. -/
theorem endpoint_minimum_of_odd_degree_ge_77 {α x : ℝ} {n : ℕ}
    (hnOdd : Odd n) (hn : 77 ≤ n) (hα : 1 < α) (hα₂ : α ≤ 2)
    (hx : -1 ≤ x) (hx₁ : x ≤ 1) :
    let gap := (Q α n).eval x - (Q α n).eval (-1)
    0 ≤ gap ∧ (gap = 0 ↔ α = 2 ∨ x = -1) ∧
      normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (1 / 10000) ≤ gap :=
  endpoint_minimum_of_odd_degree_ge_67 hnOdd (by omega) hα hα₂ hx hx₁

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
