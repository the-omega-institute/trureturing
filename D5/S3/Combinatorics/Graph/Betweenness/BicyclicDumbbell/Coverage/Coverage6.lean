/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Coverage6
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Replay coverage of the surviving six-core subdivision codes by explicit representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints6Closed
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case49
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case50
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case51
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case73
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case74
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case75
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case80
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case81
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Families.Six.Family6Case85

open MostafaSubdivision
namespace MostafaLeaf

def explicitKeys6 : List (List ℕ) :=
  ([f6_49Tree, f6_50Tree, f6_51Tree, f6_73Tree, f6_74Tree, f6_75Tree, f6_80Tree, f6_81Tree, f6_85Tree]).flatMap RepTree.keys

macro "replayMostafaCoverage6" : term =>
  `(show ∀ c ∈ residualCoreCover 6, Covered explicitKeys6 c from by
      apply residual_covered_of_endpoints replayMostafaAllEndpoints6
      intro a ha c hc
      simp only [families6, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with heq | heq | heq | heq | heq | heq | heq | heq | heq
      · subst a
        apply (replayMostafaF6Case49Covered c hc).mono
        intro key hk
        exact List.mem_flatMap.mpr ⟨f6_49Tree, by simp, hk⟩
      · subst a
        apply (replayMostafaF6Case50Covered c hc).mono
        intro key hk
        exact List.mem_flatMap.mpr ⟨f6_50Tree, by simp, hk⟩
      · subst a
        apply (replayMostafaF6Case51Covered c hc).mono
        intro key hk
        exact List.mem_flatMap.mpr ⟨f6_51Tree, by simp, hk⟩
      · subst a
        apply (replayMostafaF6Case73Covered c hc).mono
        intro key hk
        exact List.mem_flatMap.mpr ⟨f6_73Tree, by simp, hk⟩
      · subst a
        apply (replayMostafaF6Case74Covered c hc).mono
        intro key hk
        exact List.mem_flatMap.mpr ⟨f6_74Tree, by simp, hk⟩
      · subst a
        apply (replayMostafaF6Case75Covered c hc).mono
        intro key hk
        exact List.mem_flatMap.mpr ⟨f6_75Tree, by simp, hk⟩
      · subst a
        apply (replayMostafaF6Case80Covered c hc).mono
        intro key hk
        exact List.mem_flatMap.mpr ⟨f6_80Tree, by simp, hk⟩
      · subst a
        apply (replayMostafaF6Case81Covered c hc).mono
        intro key hk
        exact List.mem_flatMap.mpr ⟨f6_81Tree, by simp, hk⟩
      · subst a
        apply (replayMostafaF6Case85Covered c hc).mono
        intro key hk
        exact List.mem_flatMap.mpr ⟨f6_85Tree, by simp, hk⟩
  )
end MostafaLeaf
