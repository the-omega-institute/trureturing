/- GID: D5/S3/Analytic/Polynomial/DencilLargeOddDegree
   generality: P
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilLargeOddDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dencil's endpoint minimum on the full interval at large odd degree. -/

import D5.S3.Analytic.Polynomial.DencilRightCertificate
import D5.S3.Analytic.Polynomial.DencilSmoothCorrelation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

/-- Dencil, Conjecture 24.1 (arXiv:2612.04540v1), for odd degrees at least 155. -/
theorem endpoint_minimum_of_large_odd_degree {α x : ℝ} {n : ℕ}
    (hnOdd : Odd n) (hn : 155 ≤ n) (hα : 1 < α) (hα₂ : α ≤ 2)
    (hx : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α n).eval (-1) ≤ (Q α n).eval x := by
  by_cases hright : 3 / 4 ≤ x
  · exact endpoint_minimum_right (by omega) hα hα₂ hright hx₁
  rcases hα₂.eq_or_lt with rfl | hα₂
  · exact (param_two_endpoint_minimum (by omega) x).le
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  have hkOdd : Odd k := by
    obtain ⟨j, hj⟩ := hnOdd
    exact ⟨j - 1, by omega⟩
  have hshift : 1 + (α - 1) = α := by ring
  simpa only [hshift] using
    (endpoint_minimum_left_middle_of_large_odd_degree (t := α - 1)
      (by linarith) (by linarith) (by omega : 153 ≤ k) hkOdd hx (le_of_not_ge hright)).1

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
