/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At362N2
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
namespace Orbit3At362N2

private def code362 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[6, 1, 1, 2].get⟩

private def adj362 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 10, 12], [2, 4], [3, 8], [2, 4], [6, 11], [2, 10], [4, 9], [8, 12], [4, 11]]

private def witness362 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (9, 2), (2, 1), (7, 1), (8, 1), (3, 1), (8, 1), (4, 1), (9, 1), (8, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (8, 2), (1, 1), (6, 1), (7, 1), (2, 1), (7, 1), (3, 1), (8, 1), (7, 1), (4, 1), (5, 1)], #v[(9, 2), (8, 2), (0, 1), (7, 2), (2, 2), (1, 1), (6, 2), (1, 1), (5, 2), (1, 1), (2, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (7, 2), (0, 1), (5, 1), (6, 1), (1, 1), (6, 1), (2, 1), (7, 1), (6, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 2), (5, 1), (0, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (2, 2), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (6, 2), (1, 1), (4, 1), (5, 1), (0, 1), (5, 1), (1, 1), (6, 1), (5, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (2, 2), (5, 1), (0, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (5, 2), (2, 1), (3, 1), (4, 1), (1, 1), (4, 1), (0, 1), (5, 1), (4, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 1), (2, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 2), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled362 : Vector Nat 13 := #v[0, 22, 5, 40, 75, 8, 54, 8, 64, 2, 16, 70, 72]

private def vertices362 : Vector code362.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code362.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code362.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code362.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code362.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code362.extra 0))⟩]

private def edges362 : List (code362.Vertex × code362.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code362.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code362.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code362.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code362.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code362.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code362.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code362.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code362.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code362.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code362.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code362.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code362.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code362.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code362.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code362.extra 3))⟩, Sum.inl 2)]

private def code363 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[7, 1, 1, 1].get⟩

private def adj363 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 9, 12], [2, 4], [3, 8], [2, 4], [6, 10], [2, 4], [8, 11], [10, 12], [4, 11]]

private def witness363 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (10, 3), (2, 1), (8, 1), (9, 1), (3, 1), (9, 1), (4, 1), (9, 1), (5, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (9, 3), (1, 1), (7, 1), (8, 1), (2, 1), (8, 1), (3, 1), (8, 1), (4, 1), (5, 1), (6, 1)], #v[(10, 3), (9, 3), (0, 1), (8, 3), (2, 3), (1, 1), (7, 3), (1, 1), (6, 3), (1, 1), (5, 3), (4, 3), (3, 3)], #v[(2, 1), (1, 1), (8, 3), (0, 1), (6, 1), (7, 1), (1, 1), (7, 1), (2, 1), (7, 1), (3, 1), (4, 1), (5, 1)], #v[(8, 1), (7, 1), (2, 3), (6, 1), (0, 1), (1, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (1, 1), (0, 1), (6, 1), (2, 2), (5, 1), (2, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (7, 3), (1, 1), (5, 1), (6, 1), (0, 1), (6, 1), (1, 1), (6, 1), (2, 1), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (1, 1), (2, 2), (6, 1), (0, 1), (5, 1), (2, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (6, 3), (2, 1), (4, 1), (5, 1), (1, 1), (5, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (1, 1), (2, 2), (6, 1), (2, 2), (5, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 3), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 3), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 3), (5, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled363 : Vector Nat 13 := #v[0, 66, 9, 120, 201, 18, 162, 18, 192, 18, 210, 216, 210]

private def vertices363 : Vector code363.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code363.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code363.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code363.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code363.extra 0))⟩]

private def edges363 : List (code363.Vertex × code363.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code363.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code363.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code363.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code363.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code363.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code363.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code363.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code363.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[38, 289, 289, 290],
  [39, 289, 289, 289]]

macro "mostafaReplayOrbit3At362N2" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code362 adj362 witness362 scaled362 2 vertices362 edges362 [38, 289, 289, 290]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code363 adj363 witness363 scaled363 6 vertices363 edges363 [39, 289, 289, 289]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At362N2
