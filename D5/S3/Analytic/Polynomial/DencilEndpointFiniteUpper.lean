/- GID: D5/S3/Analytic/Polynomial/DencilEndpointFiniteUpper
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite23.odd_endpoint_minimum_le_23; instance=D5/S3/Analytic/Polynomial/DencilEndpointFiniteUpper.degree_21_checked
   digest: Extend the finite Dencil endpoint comparison using separate higher-degree replay. -/
import D5.S3.Analytic.Polynomial.DencilEndpointFinite
import D5.S3.Analytic.Polynomial.DencilEndpointStagedBatch

/-! Replay the higher-degree certificate separately from the lower degrees. -/

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
-- Replay the 41 parameter rows in bounded batches.
private theorem degree_21_checked : checkEndpointMinimum 21 8 = true := by
  dencil_staged_check 21 8

/-- Conjecture 24.1 for odd degrees from three through 21 on the full source intervals. -/
theorem odd_endpoint_minimum_le_21 {n : ℕ} {α x : ℝ}
    (hodd : Odd n) (hn₀ : 3 ≤ n) (hn₁ : n ≤ 21)
    (hα : 1 < α) (hα₂ : α ≤ 2) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α n).eval (-1) ≤ (Q α n).eval x := by
  by_cases hlow : n ≤ 19
  · exact odd_endpoint_minimum_le_19 hodd hn₀ hlow hα hα₂ hx₀ hx₁
  obtain ⟨k, hk⟩ := hodd
  have heq : n = 21 := by omega
  rw [heq] at hn₀ ⊢
  exact endpoint_minimum_of_check (n := 21) (fuel := 8) hn₀ degree_21_checked hα hα₂ hx₀ hx₁

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
