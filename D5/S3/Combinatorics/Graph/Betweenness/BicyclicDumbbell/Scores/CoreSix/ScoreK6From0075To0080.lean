/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0075To0080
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

namespace ScoreK6From0075To0080

private def code75 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 2, 0, 1].get⟩

private def adj75 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 7], [2, 8, 9], [3, 6, 9], [2, 5], [3, 8], [4, 7], [4, 5]]

private def witness75 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled75 : Vector Nat 10 := #v[0, 0, 20, 22, 18, 23, 12, 7, 9, 5]

private def vertices75 : Vector code75.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code75.extra 6))⟩]

private def edges75 : List (code75.Vertex × code75.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code75.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code75.extra 6))⟩, Sum.inl 5)]

private def code76 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 2, 1, 0].get⟩

private def adj76 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 7, 9], [2, 5, 8], [4, 6, 9], [2, 5], [3, 8], [4, 7], [3, 5]]

private def witness76 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 3), (1, 1), (5, 3), (2, 1), (3, 2), (2, 1), (4, 1), (3, 1), (4, 2)], #v[(6, 3), (0, 1), (5, 3), (1, 1), (4, 2), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(1, 1), (5, 3), (0, 1), (4, 3), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(5, 3), (1, 1), (4, 3), (0, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (1, 1), (2, 2), (2, 1), (1, 1), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 3), (3, 2), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (3, 2)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1)]]

private def scaled76 : Vector Nat 10 := #v[0, 0, 56, 62, 74, 71, 20, 29, 39, 51]

private def vertices76 : Vector code76.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code76.extra 5))⟩]

private def edges76 : List (code76.Vertex × code76.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code76.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code76.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code76.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code76.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code77 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 3, 0, 0].get⟩

private def adj77 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 7], [2, 5, 9], [3, 4, 6], [2, 5], [3, 8], [7, 9], [4, 8]]

private def witness77 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (3, 2), (2, 1), (5, 3), (4, 1), (3, 1)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 2), (2, 1), (1, 1)], #v[(3, 2), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 3), (3, 2)], #v[(5, 3), (2, 1), (4, 3), (1, 1), (3, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (4, 3), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled77 : Vector Nat 10 := #v[0, 0, 56, 76, 75, 81, 22, 23, 19, 32]

private def vertices77 : Vector code77.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code77.extra 4))⟩]

private def edges77 : List (code77.Vertex × code77.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code77.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code78 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 2, 0, 2, 0].get⟩

private def adj78 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 4, 8], [2, 3, 5], [4, 7, 9], [2, 7], [5, 6], [3, 9], [5, 8]]

private def witness78 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled78 : Vector Nat 10 := #v[0, 0, 23, 23, 33, 19, 4, 5, 4, 5]

private def vertices78 : Vector code78.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code78.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code78.extra 5))⟩]

private def edges78 : List (code78.Vertex × code78.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code78.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code78.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code78.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code78.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code78.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code79 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 2, 1, 1, 0].get⟩

private def adj79 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 8, 9], [2, 5, 8], [4, 7, 9], [2, 7], [5, 6], [3, 4], [3, 5]]

private def witness79 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (5, 2), (4, 1), (2, 1), (2, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled79 : Vector Nat 10 := #v[0, 0, 22, 18, 28, 20, 4, 6, 14, 10]

private def vertices79 : Vector code79.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code79.extra 5))⟩]

private def edges79 : List (code79.Vertex × code79.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code79.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code79.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 304, 576, 593, 834, 848, 1105],
  [32, 304, 576, 593, 834, 849, 1104],
  [32, 304, 576, 593, 835, 848, 1104],
  [32, 304, 576, 594, 832, 850, 1104],
  [32, 304, 576, 594, 833, 849, 1104]
]

macro "mostafaReplayScoreK6From0075To0080" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code75 adj75 witness75 scaled75 2 vertices75 edges75 [32, 304, 576, 593, 834, 848, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code76 adj76 witness76 scaled76 6 vertices76 edges76 [32, 304, 576, 593, 834, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code77 adj77 witness77 scaled77 6 vertices77 edges77 [32, 304, 576, 593, 835, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code78 adj78 witness78 scaled78 2 vertices78 edges78 [32, 304, 576, 594, 832, 850, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code79 adj79 witness79 scaled79 2 vertices79 edges79 [32, 304, 576, 594, 833, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0075To0080
