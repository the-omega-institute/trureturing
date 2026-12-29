/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case85
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Replay coverage of a canonical endpoint family over all admissible budgets. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case85T4

open MostafaSubdivision
namespace MostafaLeaf
set_option linter.unusedTactic false
macro "replayMostafaF6Case85Covered" : term =>
  `(show ∀ c ∈ survivorBlock f6_85Endpoints, Covered f6_85Tree.keys c from by
      apply survivorBlock_of_windows f6_85Shape (by decide) [4] rfl
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega)
        f6_85Perms f6_85Tree f6_85Witness
      intro total ht first hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst total
      exact replayMostafaF6Case85T4 first hf
  )

end MostafaLeaf
