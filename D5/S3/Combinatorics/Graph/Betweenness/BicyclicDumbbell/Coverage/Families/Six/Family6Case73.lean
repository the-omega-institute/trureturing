/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case73
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Replay coverage of a canonical endpoint family over all admissible budgets. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case73T4

open MostafaSubdivision
namespace MostafaLeaf
set_option linter.unusedTactic false
macro "replayMostafaF6Case73Covered" : term =>
  `(show ∀ c ∈ survivorBlock f6_73Endpoints, Covered f6_73Tree.keys c from by
      apply survivorBlock_of_windows f6_73Shape (by decide) [4] rfl
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega)
        f6_73Perms f6_73Tree f6_73Witness
      intro total ht first hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst total
      exact replayMostafaF6Case73T4 first hf
  )

end MostafaLeaf
