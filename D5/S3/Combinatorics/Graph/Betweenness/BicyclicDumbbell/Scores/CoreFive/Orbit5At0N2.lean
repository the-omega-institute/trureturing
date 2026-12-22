/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At0N2
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify the strict native score inequalities for a consecutive block of core-order 5 keys. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.ScoreListAssembly

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Orbit5At0N2

private def code0 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 4].get, #v[2, 2, 3, 4, 4, 4].get, #v[0, 0, 0, 0, 2, 3].get⟩

private def adj0 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 4, 5], [3, 6, 7, 9], [3, 6], [4, 5], [4, 8], [7, 9], [4, 8]]

private def witness0 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(4, 2), (4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (2, 2), (4, 4), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled0 : Vector Nat 10 := #v[0, 0, 60, 80, 82, 8, 8, 14, 2, 14]

private def vertices0 : Vector code0.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code0.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code0.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code0.extra 5))⟩]

private def edges0 : List (code0.Vertex × code0.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code0.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code0.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code0.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code0.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code0.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code0.extra 5))⟩, Sum.inl 4)]

private def code1 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 4].get, #v[2, 2, 3, 4, 4, 4].get, #v[0, 0, 0, 1, 1, 3].get⟩

private def adj1 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 5, 6], [5, 6, 7, 9], [3, 4], [3, 4], [4, 8], [7, 9], [4, 8]]

private def witness1 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(4, 2), (4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 4), (6, 4), (5, 4), (4, 4), (2, 2), (3, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled1 : Vector Nat 10 := #v[0, 0, 60, 74, 76, 32, 32, 14, 2, 14]

private def vertices1 : Vector code1.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code1.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code1.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code1.extra 5))⟩]

private def edges1 : List (code1.Vertex × code1.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code1.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code1.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code1.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code1.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code1.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code1.extra 5))⟩, Sum.inl 4)]

def keys : List (List ℕ) := [[32, 288, 560, 832, 834, 1091],
  [32, 288, 560, 833, 833, 1091]]

macro "mostafaReplayOrbit5At0N2" : term =>
  `(show MostafaFinal.ScoresOn 5 keys from
      MostafaFourCore.scoresOn_cons_of_compact code0 adj0 witness0 scaled0 4 vertices0 edges0 [32, 288, 560, 832, 834, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code1 adj1 witness1 scaled1 4 vertices1 edges1 [32, 288, 560, 833, 833, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 5))

end Orbit5At0N2
