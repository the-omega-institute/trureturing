/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Six/Family6Case75
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove coverage of a canonical endpoint family over all admissible budgets. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case75T4

open MostafaSubdivision
namespace MostafaLeaf
set_option linter.unusedTactic false
theorem f6_75Covered : ∀ c ∈ survivorBlock f6_75Endpoints, Covered f6_75Tree.keys c := by
  apply survivorBlock_of_windows f6_75Shape (by decide) [4] rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega)
    f6_75Perms f6_75Tree f6_75Witness
  intro total ht first hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  subst total
  exact f6_75Checks4 first hf
end MostafaLeaf
