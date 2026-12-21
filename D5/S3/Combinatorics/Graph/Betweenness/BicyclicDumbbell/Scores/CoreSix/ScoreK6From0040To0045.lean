/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0040To0045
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

namespace ScoreK6From0040To0045

private def code40 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 0, 1, 2].get⟩

private def adj40 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 6], [2, 7, 8], [3, 7, 9], [2, 3], [4, 5], [4, 9], [5, 8]]

private def witness40 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled40 : Vector Nat 10 := #v[0, 0, 23, 23, 19, 19, 12, 6, 6, 6]

private def vertices40 : Vector code40.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code40.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code40.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code40.extra 6))⟩]

private def edges40 : List (code40.Vertex × code40.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code40.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code40.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code40.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code40.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code40.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code40.extra 6))⟩, Sum.inl 5)]

private def code41 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 1, 0, 2].get⟩

private def adj41 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 6, 7], [2, 5, 8], [4, 7, 9], [2, 3], [3, 5], [4, 9], [5, 8]]

private def witness41 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (5, 3), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1), (4, 3), (3, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (5, 3), (2, 1), (4, 3), (1, 1), (2, 2), (3, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 2), (1, 1), (4, 3), (2, 1), (1, 1), (0, 1)]]

private def scaled41 : Vector Nat 10 := #v[0, 0, 77, 65, 69, 63, 40, 43, 11, 10]

private def vertices41 : Vector code41.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code41.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code41.extra 6))⟩]

private def edges41 : List (code41.Vertex × code41.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code41.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code41.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code41.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code41.extra 6))⟩, Sum.inl 5)]

private def code42 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 1, 1, 1].get⟩

private def adj42 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 6, 7], [2, 8, 9], [7, 8, 9], [2, 3], [3, 5], [4, 5], [4, 5]]

private def witness42 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (3, 2), (1, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 2), (0, 1), (3, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled42 : Vector Nat 10 := #v[0, 0, 26, 24, 17, 15, 16, 14, 4, 4]

private def vertices42 : Vector code42.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code42.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code42.extra 6))⟩]

private def edges42 : List (code42.Vertex × code42.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code42.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code42.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code42.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code42.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code42.extra 6))⟩, Sum.inl 5)]

private def code43 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 2, 0, 0, 0, 2].get⟩

private def adj43 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 7], [2, 5, 8], [3, 4, 9], [2, 7], [3, 6], [4, 9], [5, 8]]

private def witness43 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 2), (3, 1), (4, 3), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 2), (1, 1), (4, 3), (3, 1), (1, 1), (0, 1)]]

private def scaled43 : Vector Nat 10 := #v[0, 0, 72, 72, 74, 74, 29, 29, 11, 11]

private def vertices43 : Vector code43.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code43.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code43.extra 6))⟩]

private def edges43 : List (code43.Vertex × code43.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code43.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code43.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code43.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code43.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code43.extra 6))⟩, Sum.inl 5)]

private def code44 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 2, 0, 0, 1, 1].get⟩

private def adj44 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 7], [2, 8, 9], [3, 8, 9], [2, 7], [3, 6], [4, 5], [4, 5]]

private def witness44 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (2, 1), (3, 1), (1, 1), (1, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (0, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 2), (0, 1)]]

private def scaled44 : Vector Nat 10 := #v[0, 0, 24, 24, 17, 17, 14, 14, 5, 5]

private def vertices44 : Vector code44.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code44.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code44.extra 6))⟩]

private def edges44 : List (code44.Vertex × code44.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code44.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code44.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code44.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code44.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code44.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 304, 561, 576, 848, 1105, 1106],
  [32, 304, 561, 576, 849, 1104, 1106],
  [32, 304, 561, 576, 849, 1105, 1105],
  [32, 304, 562, 576, 848, 1104, 1106],
  [32, 304, 562, 576, 848, 1105, 1105]
]

macro "mostafaReplayScoreK6From0040To0045" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code40 adj40 witness40 scaled40 2 vertices40 edges40 [32, 304, 561, 576, 848, 1105, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code41 adj41 witness41 scaled41 6 vertices41 edges41 [32, 304, 561, 576, 849, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code42 adj42 witness42 scaled42 2 vertices42 edges42 [32, 304, 561, 576, 849, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code43 adj43 witness43 scaled43 6 vertices43 edges43 [32, 304, 562, 576, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code44 adj44 witness44 scaled44 2 vertices44 edges44 [32, 304, 562, 576, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0040To0045
