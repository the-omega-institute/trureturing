/- GID: D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71.odd_endpoint_minimum_67_to_71; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree71.degree_71_checked
   digest: Certify Dencil's endpoint minimum for odd degrees 67 through 71. -/
import D5.S3.Analytic.Polynomial.DencilThreshold77

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

/-- Conjecture 24.1 on the three odd degrees from 67 through 71.
The archived checker instance certifies the degree-71 case independently.
The uniform analytic bound gives the comparison at all three degrees. -/
theorem odd_endpoint_minimum_67_to_71 :
    ∀ (n : ℕ) (α x : ℝ), Odd n → 67 ≤ n → n ≤ 71 → 1 < α → α ≤ 2 →
      -1 ≤ x → x ≤ 1 → (Q α n).eval (-1) ≤ (Q α n).eval x := by
  intro n α x hodd hn₀ _ hα hα₂ hx₀ hx₁
  exact sub_nonneg.mp (endpoint_minimum_of_odd_degree_ge_67 hodd hn₀ hα hα₂ hx₀ hx₁).1

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
