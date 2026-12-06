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
    normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (10033 / 13455000) ≤
      lagWeight α n 2 / 100 := by
  have hn' : (113 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : 0 < normalizer α n := by
    unfold normalizer
    exact div_pos (by positivity) (by linarith)
  have hA₂ : normalizer α n ≤ 2 := by
    unfold normalizer
    apply (div_le_iff₀ (show 0 < α + n - 1 by linarith)).2
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ 2 - α by linarith)]
  let d₁ : ℝ := ((n : ℝ) - 1) / ((n : ℝ) - 1 + α - 1)
  let d₂ : ℝ := ((n : ℝ) - 2) / ((n : ℝ) - 2 + α - 1)
  have hd₁ : (9 / 10 : ℝ) ≤ d₁ := by
    dsimp [d₁]
    apply (le_div_iff₀ (by linarith : 0 < (n : ℝ) - 1 + α - 1)).2
    linarith
  have hd₂ : (9 / 10 : ℝ) ≤ d₂ := by
    dsimp [d₂]
    apply (le_div_iff₀ (by linarith : 0 < (n : ℝ) - 2 + α - 1)).2
    linarith
  have hprod := mul_le_mul hd₁ hd₂
    (show (0 : ℝ) ≤ 9 / 10 by norm_num) (by linarith : 0 ≤ d₁)
  have hg := mul_le_mul hA₂ (show x + 1 ≤ 2 by linarith)
    (show 0 ≤ x + 1 by linarith) (show (0 : ℝ) ≤ 2 by norm_num)
  have hCompare : normalizer α n * (x + 1) * (10033 / 13455000) ≤ d₁ * d₂ / 100 := by
    linarith only [hprod, hg]
  have hScale : 0 ≤ normalizer α n * (α - 1) * (2 - α) := by positivity
  have hCoeff : 6 * coeff α n 3 =
      normalizer α n * (α - 1) * (2 - α) * (d₁ * d₂) := by
    have hone : coeff α n 1 = -normalizer α n := by rw [coeff_one, normalizer, neg_div]
    rw [show (3 : ℕ) = 2 + 1 by rfl, coeff_succ_terminating hα (by omega : 2 ≤ n),
      show (2 : ℕ) = 1 + 1 by rfl, coeff_succ_terminating hα (by omega : 1 ≤ n), hone]
    dsimp [d₁, d₂]
    ring
  calc
    _ = normalizer α n * (α - 1) * (2 - α) *
        (normalizer α n * (x + 1) * (10033 / 13455000)) := by ring
    _ ≤ normalizer α n * (α - 1) * (2 - α) * (d₁ * d₂ / 100) :=
      mul_le_mul_of_nonneg_left hCompare hScale
    _ = (normalizer α n * (α - 1) * (2 - α) * (d₁ * d₂)) / 100 := by ring
    _ ≤ lagWeight α n 2 / 100 := by
      rw [← hCoeff, show lagWeight α n 2 = 6 * beta α n 2 by norm_num [lagWeight]]
      have h := coeff_le_beta hα hα₂ (by decide : 1 ≤ 2) (by omega : 2 < n)
      linarith only [h]

/-- For odd degrees at least 113, Dencil's endpoint gap has a proportional
lower bound and vanishes exactly at parameter two or at the left endpoint
(arXiv:2612.04540v1, Conjecture 24.1). -/
public theorem endpoint_minimum_of_odd_degree_ge_113 {α x : ℝ} {n : ℕ}
    (hnOdd : Odd n) (hn : 113 ≤ n) (hα : 1 < α) (hα₂ : α ≤ 2)
    (hx : -1 ≤ x) (hx₁ : x ≤ 1) :
    let gap := (Q α n).eval x - (Q α n).eval (-1)
    0 ≤ gap ∧ (gap = 0 ↔ α = 2 ∨ x = -1) ∧
      normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (10033 / 13455000) ≤ gap := by
  dsimp only
  rcases hα₂.eq_or_lt with rfl | hα₂
  · simp [param_two_endpoint_minimum (by omega : 2 ≤ n) x]
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hmargin : normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (10033 / 13455000) ≤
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
    normalizer α n ^ 2 * (α - 1) * (2 - α) * (x + 1) * (10033 / 13455000)).trans_le hmargin
  exact ⟨hgap.le, by simp [hgap.ne', hα₂.ne, hx.ne'], hmargin⟩

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
