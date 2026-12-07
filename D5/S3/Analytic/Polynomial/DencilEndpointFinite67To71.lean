/- GID: D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71.odd_endpoint_minimum_67_to_71; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree67.degree_67_checked
   digest: Reduce the odd-degree endpoint bound from 67 through 71 to the remaining checker obligations. -/
import D5.S3.Analytic.Polynomial.DencilEndpointFinite67

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree67

/-- The range comparison with the checker obligations at degrees 69 and 71 as premises. -/
theorem odd_endpoint_minimum_67_to_71 :
    ∀ (n : ℕ) (α x : ℝ), Odd n → 67 ≤ n → n ≤ 71 →
      1 < α → α ≤ 2 → -1 ≤ x → x ≤ 1 →
      (n ≠ 67 → checkEndpointMinimum n 8 = true) →
      (Q α n).eval (-1) ≤ (Q α n).eval x := by
  intro n α x _ hn₀ _ hα hα₂ hx₀ hx₁ hcheck
  by_cases hn : n = 67
  · subst n
    exact endpoint_minimum_degree_67 hα hα₂ hx₀ hx₁
  · exact endpoint_minimum_of_check (by omega) (hcheck hn) hα hα₂ hx₀ hx₁

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum.Degree67
