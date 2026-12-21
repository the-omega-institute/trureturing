/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingReduction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/UniDomination/Machine/PaddingReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Polynomial padding for fixed rational thresholds. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingSeed

set_option autoImplicit false

namespace GraphDomination45946

theorem padWord_polyTime45946 (a d : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) :
    Complexity.PolyTime (padWord a d hd h₁ h₄) :=
  MachinePadding.padWord_polyTime_of_remaining_seed a d hd h₁ h₄
    (MachinePadding.paddingSeed d) (MachinePadding.paddingSeedEncoding d)
    (MachinePadding.paddingSeedCost d) (MachinePadding.paddingSeedCost_polynomial d)
    (MachinePadding.hseed45946 d)

theorem padWord_polyRed45946 (a d : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) :
    Complexity.PolyRed (thresholdLanguage 4 1) (thresholdLanguage a d) :=
  ⟨padWord a d hd h₁ h₄, padWord_polyTime45946 a d hd h₁ h₄,
    padWord_correct a d hd h₁ h₄⟩

end GraphDomination45946
