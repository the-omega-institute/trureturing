/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At0N2
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify the strict native score inequalities for a consecutive block of core-order 3 keys. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.ScoreListAssembly

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Orbit3At0N2

private def code1 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 2, 5].get⟩

private def adj1 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 4, 5, 9], [1, 4], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [2, 8]]

private def witness1 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 4), (4, 2), (3, 2)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (5, 4), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1 : Vector Nat 10 := #v[0, 44, 92, 4, 12, 32, 16, 8, 16, 32]

private def vertices1 : Vector code1.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1.extra 3))⟩]

private def edges1 : List (code1.Vertex × code1.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[16, 288, 290, 549]]

macro "mostafaReplayOrbit3At0N2" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code1 adj1 witness1 scaled1 4 vertices1 edges1 [16, 288, 290, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At0N2
