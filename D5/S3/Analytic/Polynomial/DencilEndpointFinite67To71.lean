/- GID: D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Analytic/Polynomial/DencilEndpointFinite67To71.odd_endpoint_minimum_67_to_71; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree67.degree_67_checked
   digest: Certify Dencil's endpoint minimum for odd degrees 67 through 71. -/
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree67
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree69
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree71

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

/-- Conjecture 24.1 on the three odd degrees from 67 through 71. -/
theorem odd_endpoint_minimum_67_to_71 :
    ∀ (n : ℕ) (α x : ℝ), Odd n → 67 ≤ n → n ≤ 71 → 1 < α → α ≤ 2 →
      -1 ≤ x → x ≤ 1 → (Q α n).eval (-1) ≤ (Q α n).eval x := by
  intro n α x hodd hn₀ hn₁ hα hα₂ hx₀ hx₁
  obtain ⟨k, hk⟩ := hodd
  have degrees : n = 67 ∨ n = 69 ∨ n = 71 := by
    omega
  rcases degrees with rfl | rfl | rfl
  · exact endpoint_minimum_of_check (by omega) degree_67_checked hα hα₂ hx₀ hx₁
  · exact endpoint_minimum_of_check (by omega) degree_69_checked hα hα₂ hx₀ hx₁
  · exact endpoint_minimum_of_check (by omega) degree_71_checked hα hα₂ hx₀ hx₁

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
