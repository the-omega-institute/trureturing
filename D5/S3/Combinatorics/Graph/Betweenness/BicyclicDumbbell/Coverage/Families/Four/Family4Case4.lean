/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Four/Family4Case4
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove coverage of a canonical endpoint family over all admissible budgets. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case4T6
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case4T7
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case4T8
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case4T9
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case4T10
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case4T11

open MostafaSubdivision
namespace MostafaLeaf
set_option linter.unusedTactic false
theorem f4_4Covered : ∀ c ∈ survivorBlock f4_4Endpoints, Covered f4_4Tree.keys c := by
  apply survivorBlock_of_windows f4_4Shape (by decide) [6, 7, 8, 9, 10, 11] rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega)
    f4_4Perms f4_4Tree f4_4Witness
  intro total ht first hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact f4_4Checks6 first hf
  · exact f4_4Checks7 first hf
  · exact f4_4Checks8 first hf
  · exact f4_4Checks9 first hf
  · exact f4_4Checks10 first hf
  · exact f4_4Checks11 first hf

end MostafaLeaf
