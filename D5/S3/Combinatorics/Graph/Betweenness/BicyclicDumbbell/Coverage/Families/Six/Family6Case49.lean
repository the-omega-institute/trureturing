/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case49
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove coverage of a canonical endpoint family over all admissible budgets. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case49T4

open MostafaSubdivision
namespace MostafaLeaf
set_option linter.unusedTactic false
theorem f6_49Covered : ∀ c ∈ survivorBlock f6_49Endpoints, Covered f6_49Tree.keys c := by
  apply survivorBlock_of_windows f6_49Shape (by decide) [4] rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega)
    f6_49Perms f6_49Tree f6_49Witness
  intro total ht first hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  subst total
  exact f6_49Checks4 first hf
end MostafaLeaf
