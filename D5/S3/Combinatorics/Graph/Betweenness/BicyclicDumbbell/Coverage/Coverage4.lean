/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Coverage4
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Replay coverage of the surviving four-core subdivision codes by explicit representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints4Closed
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case2
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case3
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Four.Family4Case4

open MostafaSubdivision
namespace MostafaLeaf

def explicitKeys4 : List (List ℕ) :=
  ([f4_2Tree, f4_3Tree, f4_4Tree]).flatMap RepTree.keys

macro "replayMostafaCoverage4" : term =>
  `(show ∀ c ∈ residualCoreCover 4, Covered explicitKeys4 c from by
      apply residual_covered_of_endpoints replayMostafaAllEndpoints4
      intro a ha c hc
      simp only [families4, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with heq | heq | heq
      · subst a
        apply (replayMostafaF4Case2Covered c hc).mono
        intro key hk
        exact List.mem_flatMap.mpr ⟨f4_2Tree, by simp, hk⟩
      · subst a
        apply (replayMostafaF4Case3Covered c hc).mono
        intro key hk
        exact List.mem_flatMap.mpr ⟨f4_3Tree, by simp, hk⟩
      · subst a
        apply (replayMostafaF4Case4Covered c hc).mono
        intro key hk
        exact List.mem_flatMap.mpr ⟨f4_4Tree, by simp, hk⟩
  )
end MostafaLeaf
