/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Matching/Permanent
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Matching/Permanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The quantitative circuit bound for the permanent over the rationals. -/

import D5.S3.Combinatorics.AlgebraicComplexity.Solution

set_option autoImplicit false

namespace OmegaMatching

theorem rationalPermanent : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s : ℕ,
    Statement.Computes (Statement.perm ℚ m) s → Statement.Beyond c m s := by
  obtain ⟨c, hc, H⟩ := Solution.mainTheorem.{0}
  obtain ⟨m₀, h⟩ := H 0
  exact ⟨c, hc, m₀, fun m hm s => (h ℚ m hm s).2 (by decide)⟩

end OmegaMatching
