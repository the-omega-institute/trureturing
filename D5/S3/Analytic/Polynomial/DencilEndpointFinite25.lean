/- GID: D5/S3/Analytic/Polynomial/DencilEndpointFinite25
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilEndpointFinite25
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Analytic/Polynomial/DencilEndpointFinite25.endpoint_minimum_degree_25; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree25.degree_25_checked
   digest: Certify Dencil's endpoint minimum at degree 25. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree25
import D5.S3.Analytic.Polynomial.DencilEndpointPackedBatch

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

/-- Conjecture 24.1 at degree 25 on the full parameter and comparison intervals. -/
theorem endpoint_minimum_degree_25 {α x : ℝ}
    (hα : 1 < α) (hα₂ : α ≤ 2) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α 25).eval (-1) ≤ (Q α 25).eval x :=
  endpoint_minimum_of_check (n := 25) (fuel := 8) (by decide) degree_25_checked hα hα₂ hx₀ hx₁

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
