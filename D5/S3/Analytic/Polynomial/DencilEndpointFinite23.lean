/- GID: D5/S3/Analytic/Polynomial/DencilEndpointFinite23
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilEndpointFinite23
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Analytic/Polynomial/DencilEndpointFinite23.odd_endpoint_minimum_le_23; instance=D5/S3/Analytic/Polynomial/DencilEndpointFinite23.degree_23_checked
   digest: Extend the finite Dencil endpoint comparison through odd degree 23. -/
import D5.S3.Analytic.Polynomial.DencilEndpointFiniteUpper
import D5.S3.Analytic.Polynomial.DencilEndpointReplay

/-! Extend the verified odd degrees using the staged integer replay. -/

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
-- Replay all 45 parameter rows and their dyadic subdivisions.
private theorem degree_23_checked : checkEndpointMinimum 23 8 = true := by
  dencil_endpoint_replay 23 8

/-- Conjecture 24.1 for odd degrees from three through 23 on the full source intervals. -/
theorem odd_endpoint_minimum_le_23 {n : ℕ} {α x : ℝ}
    (hodd : Odd n) (hn₀ : 3 ≤ n) (hn₁ : n ≤ 23)
    (hα : 1 < α) (hα₂ : α ≤ 2) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α n).eval (-1) ≤ (Q α n).eval x := by
  by_cases hlow : n ≤ 21
  · exact odd_endpoint_minimum_le_21 hodd hn₀ hlow hα hα₂ hx₀ hx₁
  obtain ⟨k, hk⟩ := hodd
  have heq : n = 23 := by omega
  rw [heq] at hn₀ ⊢
  exact endpoint_minimum_of_check (n := 23) (fuel := 8) hn₀ degree_23_checked hα hα₂ hx₀ hx₁

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
