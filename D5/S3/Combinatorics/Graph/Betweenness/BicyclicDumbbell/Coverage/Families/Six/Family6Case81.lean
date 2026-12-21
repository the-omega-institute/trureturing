/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case81
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove coverage of a canonical endpoint family over all admissible budgets. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case81T4

open MostafaSubdivision
namespace MostafaLeaf
set_option linter.unusedTactic false
theorem f6_81Covered : ∀ c ∈ survivorBlock f6_81Endpoints, Covered f6_81Tree.keys c := by
  apply survivorBlock_of_windows f6_81Shape (by decide) [4] rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega)
    f6_81Perms f6_81Tree f6_81Witness
  intro total ht first hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  subst total
  exact f6_81Checks4 first hf
end MostafaLeaf
