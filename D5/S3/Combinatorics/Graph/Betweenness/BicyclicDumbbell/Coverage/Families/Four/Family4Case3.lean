/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Four/Family4Case3
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove coverage of a canonical endpoint family over all admissible budgets. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case3T6
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case3T7
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case3T8
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case3T9
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case3T10
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case3T11

open MostafaSubdivision
namespace MostafaLeaf
set_option linter.unusedTactic false
theorem f4_3Covered : ∀ c ∈ survivorBlock f4_3Endpoints, Covered f4_3Tree.keys c := by
  apply survivorBlock_of_windows f4_3Shape (by decide) [6, 7, 8, 9, 10, 11] rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega)
    f4_3Perms f4_3Tree f4_3Witness
  intro total ht first hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact f4_3Checks6 first hf
  · exact f4_3Checks7 first hf
  · exact f4_3Checks8 first hf
  · exact f4_3Checks9 first hf
  · exact f4_3Checks10 first hf
  · exact f4_3Checks11 first hf

end MostafaLeaf
