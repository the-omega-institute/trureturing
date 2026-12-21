/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0105To0110
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for five six-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK6From0105To0110

private def code105 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 1, 0, 0, 1].get⟩

private def adj105 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 8], [1, 5], [5, 6, 7], [3, 4], [2, 4, 9], [4, 8, 9], [2, 7], [6, 7]]

private def witness105 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 2)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 2)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled105 : Vector Nat 10 := #v[0, 0, 18, 16, 37, 28, 24, 14, 4, 1]

private def vertices105 : Vector code105.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code105.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code105.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code105.extra 3))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code105.extra 6))⟩]

private def edges105 : List (code105.Vertex × code105.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code105.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code105.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code105.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code105.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code105.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code105.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code105.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code105.extra 6))⟩, Sum.inl 5)]

private def code106 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 1, 0, 1, 0].get⟩

private def adj106 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 8], [1, 5], [5, 6, 9], [3, 4], [2, 4, 7], [6, 8, 9], [2, 7], [4, 7]]

private def witness106 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (4, 3)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (6, 3), (4, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (3, 3)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (5, 3), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (3, 3), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (4, 3), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (2, 2)], #v[(3, 2), (5, 2), (2, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (1, 1)], #v[(2, 1), (6, 3), (1, 1), (5, 3), (3, 3), (4, 3), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(4, 3), (4, 1), (3, 3), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (0, 1)]]

private def scaled106 : Vector Nat 10 := #v[0, 0, 59, 48, 115, 84, 90, 36, 10, 20]

private def vertices106 : Vector code106.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code106.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code106.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code106.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩]

private def edges106 : List (code106.Vertex × code106.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code106.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code106.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code106.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code106.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code106.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code106.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code107 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 1, 1, 0, 0].get⟩

private def adj107 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 8], [1, 5], [5, 7, 9], [3, 4], [2, 7, 9], [4, 6, 8], [2, 7], [4, 6]]

private def witness107 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 3), (1, 1), (6, 3), (4, 3), (5, 3), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(7, 3), (0, 1), (6, 3), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (6, 3), (0, 1), (5, 3), (3, 3), (4, 3), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(6, 3), (1, 1), (5, 3), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (3, 1)], #v[(4, 3), (3, 1), (3, 3), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(5, 3), (2, 1), (4, 3), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (0, 1), (3, 3)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 3), (0, 1)]]

private def scaled107 : Vector Nat 10 := #v[0, 0, 53, 48, 113, 84, 57, 75, 22, 28]

private def vertices107 : Vector code107.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code107.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code107.extra 4))⟩]

private def edges107 : List (code107.Vertex × code107.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code107.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code107.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code107.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code107.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code107.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code108 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 2, 0, 0, 0].get⟩

private def adj108 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 8], [1, 5], [5, 6, 7], [3, 4], [2, 4, 7], [4, 6, 9], [2, 9], [7, 8]]

private def witness108 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (6, 2), (5, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (5, 2), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (4, 2), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(2, 1), (6, 2), (1, 1), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1)]]

private def scaled108 : Vector Nat 10 := #v[0, 0, 22, 16, 36, 28, 24, 14, 4, 6]

private def vertices108 : Vector code108.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code108.extra 3))⟩]

private def edges108 : List (code108.Vertex × code108.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code108.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code108.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code108.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code109 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 1, 1, 0, 0, 0].get⟩

private def adj109 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 8, 9], [1, 5], [5, 6, 7], [3, 4], [4, 7, 8], [4, 6, 9], [2, 6], [2, 7]]

private def witness109 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 2), (1, 1), (6, 2), (4, 2), (5, 2), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(7, 2), (0, 1), (6, 2), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (6, 2), (0, 1), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(6, 2), (1, 1), (5, 2), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled109 : Vector Nat 10 := #v[0, 0, 18, 16, 36, 28, 18, 18, 12, 12]

private def vertices109 : Vector code109.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code109.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code109.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code109.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code109.extra 3))⟩]

private def edges109 : List (code109.Vertex × code109.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code109.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code109.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code109.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code109.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code109.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code109.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code109.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code109.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 306, 576, 593, 832, 848, 1105],
  [32, 306, 576, 593, 832, 849, 1104],
  [32, 306, 576, 593, 833, 848, 1104],
  [32, 306, 576, 594, 832, 848, 1104],
  [32, 306, 577, 593, 832, 848, 1104]
]

macro "mostafaReplayScoreK6From0105To0110" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code105 adj105 witness105 scaled105 2 vertices105 edges105 [32, 306, 576, 593, 832, 848, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code106 adj106 witness106 scaled106 6 vertices106 edges106 [32, 306, 576, 593, 832, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code107 adj107 witness107 scaled107 6 vertices107 edges107 [32, 306, 576, 593, 833, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code108 adj108 witness108 scaled108 2 vertices108 edges108 [32, 306, 576, 594, 832, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code109 adj109 witness109 scaled109 2 vertices109 edges109 [32, 306, 577, 593, 832, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0105To0110
