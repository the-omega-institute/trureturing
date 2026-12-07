/- GID: D5/S3/Analytic/Polynomial/DencilEndpointFinite67
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilEndpointFinite67
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Analytic/Polynomial/DencilEndpointFinite67.endpoint_minimum_degree_67; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree67.degree_67_checked
   digest: Certify Dencil's endpoint minimum at degree 67. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree67

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

/-- Conjecture 24.1 at degree 67 on the full parameter and comparison intervals. -/
theorem endpoint_minimum_degree_67 {α x : ℝ}
    (hα : 1 < α) (hα₂ : α ≤ 2) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α 67).eval (-1) ≤ (Q α 67).eval x :=
  endpoint_minimum_of_check (n := 67) (fuel := 8) (by decide) degree_67_checked hα hα₂ hx₀ hx₁

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
