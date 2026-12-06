/- GID: D5/S3/Analytic/Polynomial/DencilThreshold117
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilThreshold117
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dencil's full-interval endpoint comparison for odd degrees at least 117. -/

module

public import D5.S3.Analytic.Polynomial.DencilRightCertificate
import all D5.S3.Analytic.Polynomial.DencilLeftMiddleBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

/-- Dencil's endpoint inequality on the full parameter and evaluation intervals
for all odd degrees at least 117 (arXiv:2612.04540v1, Conjecture 24.1). -/
public theorem endpoint_minimum_of_odd_degree_ge_117 {α x : ℝ} {n : ℕ}
    (hnOdd : Odd n) (hn : 117 ≤ n) (hα : 1 < α) (hα₂ : α ≤ 2)
    (hx : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α n).eval (-1) ≤ (Q α n).eval x := by
  rcases le_total x (3 / 4) with hleft | hright
  · rcases hα₂.eq_or_lt with rfl | hα₂
    · exact (param_two_endpoint_minimum (by omega) x).le
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    have hkOdd : Odd k := by
      obtain ⟨j, hj⟩ := hnOdd
      exact ⟨j - 1, by omega⟩
    have hshift : 1 + (α - 1) = α := by ring
    simpa only [hshift] using
      (endpoint_minimum_left_middle (t := α - 1)
        (by linarith) (by linarith) (by omega : 115 ≤ k) hkOdd hx hleft).1
  · exact endpoint_minimum_right (by omega) hα hα₂ hright hx₁

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
