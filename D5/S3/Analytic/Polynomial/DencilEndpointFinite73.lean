/- GID: D5/S3/Analytic/Polynomial/DencilEndpointFinite73
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilEndpointFinite73
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Analytic/Polynomial/DencilEndpointFinite73.endpoint_minimum_degree_73; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree73.degree_73_checked
   digest: Certify Dencil's endpoint minimum at degree 73. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree73

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

/-- Conjecture 24.1 at degree 73 on the full parameter and comparison intervals. -/
theorem endpoint_minimum_degree_73 {α x : ℝ}
    (hα : 1 < α) (hα₂ : α ≤ 2) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α 73).eval (-1) ≤ (Q α 73).eval x :=
  endpoint_minimum_of_check (n := 73) (fuel := 8) (by decide) degree_73_checked hα hα₂ hx₀ hx₁

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
