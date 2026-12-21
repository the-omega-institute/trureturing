/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0070To0075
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

namespace ScoreK6From0070To0075

private def code70 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 0, 2, 1].get⟩

private def adj70 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 4, 7], [2, 3, 9], [6, 8, 9], [2, 5], [3, 8], [5, 7], [4, 5]]

private def witness70 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 1), (2, 1), (3, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (1, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 2)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled70 : Vector Nat 10 := #v[0, 0, 22, 24, 27, 14, 8, 7, 7, 5]

private def vertices70 : Vector code70.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code70.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code70.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code70.extra 6))⟩]

private def edges70 : List (code70.Vertex × code70.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code70.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code70.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code70.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code70.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code70.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code70.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code70.extra 6))⟩, Sum.inl 5)]

private def code71 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 0, 3, 0].get⟩

private def adj71 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 4, 7], [2, 3, 5], [4, 6, 9], [2, 5], [3, 8], [7, 9], [5, 8]]

private def witness71 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 3), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(5, 3), (3, 1), (4, 3), (2, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 2), (3, 2), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled71 : Vector Nat 10 := #v[0, 0, 59, 80, 93, 60, 16, 25, 17, 28]

private def vertices71 : Vector code71.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code71.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code71.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code71.extra 5))⟩]

private def edges71 : List (code71.Vertex × code71.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code71.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code71.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code71.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code71.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code71.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code71.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code72 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 1, 0, 2].get⟩

private def adj72 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 7], [2, 7, 8], [3, 6, 9], [2, 5], [3, 4], [4, 9], [5, 8]]

private def witness72 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 3), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 3), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 2)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1)]]

private def scaled72 : Vector Nat 10 := #v[0, 0, 62, 62, 63, 63, 32, 32, 17, 17]

private def vertices72 : Vector code72.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code72.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code72.extra 6))⟩]

private def edges72 : List (code72.Vertex × code72.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code72.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code72.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code72.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code72.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code72.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code72.extra 6))⟩, Sum.inl 5)]

private def code73 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 1, 1, 1].get⟩

private def adj73 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 7, 8], [2, 7, 9], [6, 8, 9], [2, 5], [3, 4], [3, 5], [4, 5]]

private def witness73 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled73 : Vector Nat 10 := #v[0, 0, 20, 20, 23, 17, 8, 15, 11, 4]

private def vertices73 : Vector code73.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code73.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code73.extra 6))⟩]

private def edges73 : List (code73.Vertex × code73.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code73.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code73.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code73.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code73.extra 6))⟩, Sum.inl 5)]

private def code74 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 1, 2, 0].get⟩

private def adj74 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 7, 8], [2, 5, 7], [4, 6, 9], [2, 5], [3, 4], [3, 9], [5, 8]]

private def witness74 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1), (5, 3), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (4, 2), (5, 3), (2, 1), (2, 1), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1), (4, 3), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (4, 3), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (2, 1)], #v[(3, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (5, 3), (1, 1), (4, 3), (2, 2), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 2)], #v[(5, 3), (2, 1), (4, 3), (1, 1), (3, 2), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1)]]

private def scaled74 : Vector Nat 10 := #v[0, 0, 58, 64, 85, 58, 16, 57, 25, 33]

private def vertices74 : Vector code74.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code74.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code74.extra 5))⟩]

private def edges74 : List (code74.Vertex × code74.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code74.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code74.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code74.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code74.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code74.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 304, 576, 593, 832, 850, 1105],
  [32, 304, 576, 593, 832, 851, 1104],
  [32, 304, 576, 593, 833, 848, 1106],
  [32, 304, 576, 593, 833, 849, 1105],
  [32, 304, 576, 593, 833, 850, 1104]
]

macro "mostafaReplayScoreK6From0070To0075" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code70 adj70 witness70 scaled70 2 vertices70 edges70 [32, 304, 576, 593, 832, 850, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code71 adj71 witness71 scaled71 6 vertices71 edges71 [32, 304, 576, 593, 832, 851, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code72 adj72 witness72 scaled72 6 vertices72 edges72 [32, 304, 576, 593, 833, 848, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code73 adj73 witness73 scaled73 2 vertices73 edges73 [32, 304, 576, 593, 833, 849, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code74 adj74 witness74 scaled74 6 vertices74 edges74 [32, 304, 576, 593, 833, 850, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0070To0075
