/- GID: D5/S3/Analytic/Polynomial/DencilEndpointFinite69
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilEndpointFinite69
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Analytic/Polynomial/DencilEndpointFinite69.endpoint_minimum_degree_69; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree69.degree_69_checked
   digest: Certify Dencil's endpoint minimum at degree 69. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree69

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

/-- Conjecture 24.1 at degree 69 on the full parameter and comparison intervals. -/
theorem endpoint_minimum_degree_69 {α x : ℝ}
    (hα : 1 < α) (hα₂ : α ≤ 2) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α 69).eval (-1) ≤ (Q α 69).eval x :=
  endpoint_minimum_of_check (n := 69) (fuel := 8) (by decide) degree_69_checked hα hα₂ hx₀ hx₁

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
