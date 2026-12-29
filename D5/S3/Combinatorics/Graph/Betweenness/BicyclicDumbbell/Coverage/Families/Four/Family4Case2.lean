/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Four/Family4Case2
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Replay coverage of a canonical endpoint family over all admissible budgets. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case2T6
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case2T7
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case2T8
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case2T9
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case2T10
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case2T11

open MostafaSubdivision
namespace MostafaLeaf
set_option linter.unusedTactic false
macro "replayMostafaF4Case2Covered" : term =>
  `(show ∀ c ∈ survivorBlock f4_2Endpoints, Covered f4_2Tree.keys c from by
      apply survivorBlock_of_windows f4_2Shape (by decide) [6, 7, 8, 9, 10, 11] rfl
        (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega)
        f4_2Perms f4_2Tree f4_2Witness
      intro total ht first hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with heq | heq | heq | heq | heq | heq
      · subst total
        exact replayMostafaF4Case2T6 first hf
      · subst total
        exact replayMostafaF4Case2T7 first hf
      · subst total
        exact replayMostafaF4Case2T8 first hf
      · subst total
        exact replayMostafaF4Case2T9 first hf
      · subst total
        exact replayMostafaF4Case2T10 first hf
      · subst total
        exact replayMostafaF4Case2T11 first hf
  )

end MostafaLeaf
