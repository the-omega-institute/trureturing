/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6RowsFrom0055To0090
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for 35 six-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK6From0055To0060

private def code55 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[1, 1, 0, 0, 0, 0, 2].get⟩

private def adj55 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 6], [2, 5], [3, 4, 7], [3, 7, 8], [5, 6, 9], [6, 9], [7, 8]]

private def witness55 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 3)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 3)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 3), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 3)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 3), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 3), (2, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (5, 3), (2, 1), (4, 3), (3, 3), (1, 1), (2, 2), (0, 1), (1, 1)], #v[(5, 3), (4, 3), (4, 1), (3, 3), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1)]]

private def scaled55 : Vector Nat 10 := #v[0, 48, 0, 99, 48, 99, 54, 54, 9, 9]

private def vertices55 : Vector code55.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code55.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code55.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code55.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code55.extra 6))⟩]

private def edges55 : List (code55.Vertex × code55.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code55.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code55.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code55.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code55.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code55.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code55.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code55.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code55.extra 6))⟩, Sum.inl 5)]

private def code56 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[1, 1, 0, 0, 0, 1, 1].get⟩

private def adj56 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 6], [2, 5], [3, 4, 7], [3, 8, 9], [5, 8, 9], [6, 7], [6, 7]]

private def witness56 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1)]]

private def scaled56 : Vector Nat 10 := #v[0, 16, 0, 34, 16, 34, 13, 13, 1, 1]

private def vertices56 : Vector code56.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code56.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code56.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code56.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code56.extra 6))⟩]

private def edges56 : List (code56.Vertex × code56.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code56.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code56.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code56.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code56.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code56.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code56.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code56.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code56.extra 6))⟩, Sum.inl 5)]

private def code57 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 4, 5, 5, 5].get, #v[0, 0, 0, 2, 0, 2, 0].get⟩

private def adj57 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 8], [2, 5, 7], [3, 4, 9], [2, 7], [4, 6], [3, 9], [5, 8]]

private def witness57 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (5, 2), (4, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (3, 2)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (4, 2), (3, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (2, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (5, 4), (4, 2)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (5, 4), (4, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]

private def scaled57 : Vector Nat 10 := #v[0, 0, 44, 44, 84, 84, 4, 12, 4, 12]

private def vertices57 : Vector code57.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code57.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code57.extra 5))⟩]

private def edges57 : List (code57.Vertex × code57.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code57.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code57.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code57.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code57.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code58 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 4, 5, 5, 5].get, #v[0, 0, 0, 2, 1, 1, 0].get⟩

private def adj58 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 8, 9], [2, 5, 7], [4, 8, 9], [2, 7], [4, 6], [3, 5], [3, 5]]

private def witness58 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (4, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (4, 2), (3, 2), (6, 4), (5, 2), (2, 1), (2, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (3, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (3, 2), (2, 2), (5, 4), (4, 2), (1, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 2), (2, 1), (2, 2), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (6, 4), (1, 1), (5, 4), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (4, 2)], #v[(3, 2), (5, 2), (2, 2), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (2, 2)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 2), (0, 1)]]

private def scaled58 : Vector Nat 10 := #v[0, 0, 44, 34, 84, 82, 4, 12, 24, 24]

private def vertices58 : Vector code58.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code58.extra 5))⟩]

private def edges58 : List (code58.Vertex × code58.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code58.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code58.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code59 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 4, 5, 5, 5].get, #v[0, 0, 1, 1, 1, 1, 0].get⟩

private def adj59 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 8, 9], [5, 6, 7], [4, 8, 9], [2, 4], [2, 4], [3, 5], [3, 5]]

private def witness59 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 4), (1, 1), (6, 4), (3, 2), (4, 2), (2, 1), (2, 1), (5, 2), (5, 2)], #v[(7, 4), (0, 1), (6, 4), (1, 1), (4, 2), (3, 2), (5, 2), (5, 2), (2, 1), (2, 1)], #v[(1, 1), (6, 4), (0, 1), (5, 4), (2, 2), (3, 2), (1, 1), (1, 1), (4, 2), (4, 2)], #v[(6, 4), (1, 1), (5, 4), (0, 1), (3, 2), (2, 2), (4, 2), (4, 2), (1, 1), (1, 1)], #v[(3, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 2), (3, 2), (3, 2), (2, 2), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (1, 1), (2, 1), (0, 1), (2, 2), (3, 1), (3, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (1, 1), (2, 1), (2, 2), (0, 1), (3, 1), (3, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (2, 2)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 2), (0, 1)]]

private def scaled59 : Vector Nat 10 := #v[0, 0, 34, 34, 82, 82, 24, 24, 24, 24]

private def vertices59 : Vector code59.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code59.extra 5))⟩]

private def edges59 : List (code59.Vertex × code59.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code59.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code59.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code59.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

def keys : List (List Nat) := [
  [33, 305, 560, 576, 848, 1104, 1106],
  [33, 305, 560, 576, 848, 1105, 1105],
  [32, 304, 576, 578, 848, 850, 1104],
  [32, 304, 576, 578, 849, 849, 1104],
  [32, 304, 577, 577, 849, 849, 1104]
]

macro "mostafaReplayScoreK6From0055To0060" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code55 adj55 witness55 scaled55 6 vertices55 edges55 [33, 305, 560, 576, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code56 adj56 witness56 scaled56 2 vertices56 edges56 [33, 305, 560, 576, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code57 adj57 witness57 scaled57 4 vertices57 edges57 [32, 304, 576, 578, 848, 850, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code58 adj58 witness58 scaled58 4 vertices58 edges58 [32, 304, 576, 578, 849, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code59 adj59 witness59 scaled59 4 vertices59 edges59 [32, 304, 577, 577, 849, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0055To0060

namespace ScoreK6From0060To0065

private def code60 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 0, 0, 4].get⟩

private def adj60 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 5], [2, 3, 6], [2, 3, 9], [4, 7], [6, 8], [7, 9], [5, 8]]

private def witness60 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled60 : Vector Nat 10 := #v[0, 0, 19, 19, 22, 22, 12, 6, 6, 12]

private def vertices60 : Vector code60.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code60.extra 6))⟩]

private def edges60 : List (code60.Vertex × code60.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code60.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code60.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code60.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code60.extra 6))⟩), (Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code60.extra 6))⟩, Sum.inl 5)]

private def code61 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 0, 1, 3].get⟩

private def adj61 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 6], [2, 3, 7], [2, 6, 9], [3, 5], [4, 8], [7, 9], [5, 8]]

private def witness61 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled61 : Vector Nat 10 := #v[0, 0, 20, 20, 25, 19, 8, 9, 4, 7]

private def vertices61 : Vector code61.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code61.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code61.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code61.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code61.extra 6))⟩]

private def edges61 : List (code61.Vertex × code61.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code61.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code61.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code61.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code61.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code61.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code61.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code61.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code61.extra 6))⟩, Sum.inl 5)]

private def code62 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 0, 2, 2].get⟩

private def adj62 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 6], [2, 3, 8], [2, 7, 9], [3, 7], [5, 6], [4, 9], [5, 8]]

private def witness62 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled62 : Vector Nat 10 := #v[0, 0, 21, 23, 26, 17, 7, 8, 6, 4]

private def vertices62 : Vector code62.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code62.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code62.extra 6))⟩]

private def edges62 : List (code62.Vertex × code62.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code62.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code62.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code62.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code62.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code62.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code62.extra 6))⟩, Sum.inl 5)]

private def code63 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 0, 3, 1].get⟩

private def adj63 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 6], [2, 3, 9], [2, 8, 9], [3, 7], [6, 8], [5, 7], [4, 5]]

private def witness63 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 2), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled63 : Vector Nat 10 := #v[0, 0, 20, 26, 24, 16, 10, 8, 10, 4]

private def vertices63 : Vector code63.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code63.extra 6))⟩]

private def edges63 : List (code63.Vertex × code63.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code63.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code63.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code63.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code63.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code63.extra 6))⟩, Sum.inl 5)]

private def code64 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 0, 4, 0].get⟩

private def adj64 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 6], [2, 3, 5], [2, 4, 9], [3, 7], [6, 8], [7, 9], [5, 8]]

private def witness64 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (3, 1), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled64 : Vector Nat 10 := #v[0, 0, 16, 28, 24, 18, 12, 8, 8, 12]

private def vertices64 : Vector code64.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code64.extra 5))⟩]

private def edges64 : List (code64.Vertex × code64.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code64.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code64.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code64.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code64.extra 5))⟩), (Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 304, 576, 592, 832, 848, 1108],
  [32, 304, 576, 592, 832, 849, 1107],
  [32, 304, 576, 592, 832, 850, 1106],
  [32, 304, 576, 592, 832, 851, 1105],
  [32, 304, 576, 592, 832, 852, 1104]
]

macro "mostafaReplayScoreK6From0060To0065" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code60 adj60 witness60 scaled60 2 vertices60 edges60 [32, 304, 576, 592, 832, 848, 1108]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code61 adj61 witness61 scaled61 2 vertices61 edges61 [32, 304, 576, 592, 832, 849, 1107]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code62 adj62 witness62 scaled62 2 vertices62 edges62 [32, 304, 576, 592, 832, 850, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code63 adj63 witness63 scaled63 2 vertices63 edges63 [32, 304, 576, 592, 832, 851, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code64 adj64 witness64 scaled64 2 vertices64 edges64 [32, 304, 576, 592, 832, 852, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0060To0065

namespace ScoreK6From0065To0070

private def code65 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 1, 1, 2].get⟩

private def adj65 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 6, 7], [2, 6, 8], [2, 7, 9], [3, 4], [3, 5], [4, 9], [5, 8]]

private def witness65 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled65 : Vector Nat 10 := #v[0, 0, 20, 20, 21, 21, 13, 13, 4, 4]

private def vertices65 : Vector code65.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code65.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code65.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code65.extra 6))⟩]

private def edges65 : List (code65.Vertex × code65.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code65.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code65.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code65.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code65.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code65.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code65.extra 6))⟩, Sum.inl 5)]

private def code66 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 1, 2, 1].get⟩

private def adj66 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 6, 7], [2, 6, 9], [2, 8, 9], [3, 4], [3, 8], [5, 7], [4, 5]]

private def witness66 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (3, 1), (3, 2), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled66 : Vector Nat 10 := #v[0, 0, 19, 22, 22, 16, 18, 10, 12, 3]

private def vertices66 : Vector code66.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code66.extra 6))⟩]

private def edges66 : List (code66.Vertex × code66.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code66.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code66.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code66.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code66.extra 6))⟩, Sum.inl 5)]

private def code67 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 1, 3, 0].get⟩

private def adj67 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 6, 7], [2, 5, 6], [2, 4, 9], [3, 4], [3, 8], [7, 9], [5, 8]]

private def witness67 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled67 : Vector Nat 10 := #v[0, 0, 16, 24, 22, 16, 20, 10, 10, 12]

private def vertices67 : Vector code67.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code67.extra 5))⟩]

private def edges67 : List (code67.Vertex × code67.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code67.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code67.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code67.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code68 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 2, 2, 0].get⟩

private def adj68 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 6, 8], [2, 5, 7], [2, 4, 9], [3, 7], [4, 6], [3, 9], [5, 8]]

private def witness68 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (2, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled68 : Vector Nat 10 := #v[0, 0, 16, 22, 18, 18, 14, 16, 14, 16]

private def vertices68 : Vector code68.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code68.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code68.extra 5))⟩]

private def edges68 : List (code68.Vertex × code68.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code68.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code68.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code68.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code68.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code69 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 0, 1, 2].get⟩

private def adj69 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 4, 7], [2, 3, 8], [6, 7, 9], [2, 5], [3, 5], [4, 9], [5, 8]]

private def witness69 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 3), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 3), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (4, 2), (3, 2), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled69 : Vector Nat 10 := #v[0, 0, 65, 65, 78, 48, 26, 26, 20, 14]

private def vertices69 : Vector code69.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code69.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code69.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code69.extra 6))⟩]

private def edges69 : List (code69.Vertex × code69.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code69.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code69.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code69.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code69.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code69.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code69.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 304, 576, 592, 833, 849, 1106],
  [32, 304, 576, 592, 833, 850, 1105],
  [32, 304, 576, 592, 833, 851, 1104],
  [32, 304, 576, 592, 834, 850, 1104],
  [32, 304, 576, 593, 832, 849, 1106]
]

macro "mostafaReplayScoreK6From0065To0070" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code65 adj65 witness65 scaled65 2 vertices65 edges65 [32, 304, 576, 592, 833, 849, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code66 adj66 witness66 scaled66 2 vertices66 edges66 [32, 304, 576, 592, 833, 850, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code67 adj67 witness67 scaled67 2 vertices67 edges67 [32, 304, 576, 592, 833, 851, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code68 adj68 witness68 scaled68 2 vertices68 edges68 [32, 304, 576, 592, 834, 850, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code69 adj69 witness69 scaled69 6 vertices69 edges69 [32, 304, 576, 593, 832, 849, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0065To0070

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

namespace ScoreK6From0080To0085

private def code80 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 2, 2, 0, 0].get⟩

private def adj80 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 8], [2, 5, 9], [3, 4, 7], [2, 7], [5, 6], [3, 9], [4, 8]]

private def witness80 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled80 : Vector Nat 10 := #v[0, 0, 21, 21, 27, 27, 4, 7, 4, 7]

private def vertices80 : Vector code80.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code80.extra 4))⟩]

private def edges80 : List (code80.Vertex × code80.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code80.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code80.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code81 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 1, 1, 1, 1, 0].get⟩

private def adj81 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 8, 9], [5, 6, 8], [4, 7, 9], [2, 4], [2, 5], [3, 4], [3, 5]]

private def witness81 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled81 : Vector Nat 10 := #v[0, 0, 18, 18, 22, 22, 12, 12, 12, 12]

private def vertices81 : Vector code81.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code81.extra 5))⟩]

private def edges81 : List (code81.Vertex × code81.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code81.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code81.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code82 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 0, 0, 0, 3].get⟩

private def adj82 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 4], [3, 5, 6], [2, 4, 7], [2, 4, 9], [5, 8], [7, 9], [6, 8]]

private def witness82 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 2), (2, 1), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (3, 3), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 3), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 3), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled82 : Vector Nat 10 := #v[0, 0, 55, 48, 91, 67, 67, 23, 10, 23]

private def vertices82 : Vector code82.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code82.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code82.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code82.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code82.extra 6))⟩]

private def edges82 : List (code82.Vertex × code82.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code82.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code82.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code82.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code82.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code82.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code82.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code82.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code82.extra 6))⟩, Sum.inl 5)]

private def code83 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 0, 0, 1, 2].get⟩

private def adj83 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 4], [3, 5, 7], [2, 4, 8], [2, 7, 9], [4, 6], [5, 9], [6, 8]]

private def witness83 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled83 : Vector Nat 10 := #v[0, 0, 18, 16, 31, 26, 14, 9, 5, 3]

private def vertices83 : Vector code83.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code83.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code83.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code83.extra 6))⟩]

private def edges83 : List (code83.Vertex × code83.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code83.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code83.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code83.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code83.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code83.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code83.extra 6))⟩, Sum.inl 5)]

private def code84 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 0, 0, 2, 1].get⟩

private def adj84 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 4], [3, 5, 7], [2, 4, 9], [2, 8, 9], [4, 8], [6, 7], [5, 6]]

private def witness84 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 3), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 3), (1, 1)], #v[(2, 1), (5, 3), (1, 1), (4, 3), (3, 3), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 3), (1, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled84 : Vector Nat 10 := #v[0, 0, 59, 48, 101, 81, 37, 26, 21, 11]

private def vertices84 : Vector code84.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code84.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code84.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code84.extra 6))⟩]

private def edges84 : List (code84.Vertex × code84.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code84.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code84.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code84.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code84.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code84.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code84.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 304, 576, 594, 834, 848, 1104],
  [32, 304, 577, 593, 833, 849, 1104],
  [32, 305, 576, 592, 832, 848, 1107],
  [32, 305, 576, 592, 832, 849, 1106],
  [32, 305, 576, 592, 832, 850, 1105]
]

macro "mostafaReplayScoreK6From0080To0085" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code80 adj80 witness80 scaled80 2 vertices80 edges80 [32, 304, 576, 594, 834, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code81 adj81 witness81 scaled81 2 vertices81 edges81 [32, 304, 577, 593, 833, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code82 adj82 witness82 scaled82 6 vertices82 edges82 [32, 305, 576, 592, 832, 848, 1107]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code83 adj83 witness83 scaled83 2 vertices83 edges83 [32, 305, 576, 592, 832, 849, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code84 adj84 witness84 scaled84 6 vertices84 edges84 [32, 305, 576, 592, 832, 850, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0080To0085

namespace ScoreK6From0085To0090

private def code85 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 0, 0, 3, 0].get⟩

private def adj85 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 4], [3, 5, 7], [2, 4, 6], [2, 5, 9], [4, 8], [7, 9], [6, 8]]

private def witness85 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled85 : Vector Nat 10 := #v[0, 0, 16, 16, 36, 26, 14, 10, 6, 8]

private def vertices85 : Vector code85.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code85.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code85.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code85.extra 5))⟩]

private def edges85 : List (code85.Vertex × code85.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code85.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code85.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code85.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code85.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code85.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code85.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code86 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 0, 1, 1, 1].get⟩

private def adj86 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 4], [3, 7, 8], [2, 7, 9], [2, 8, 9], [4, 5], [4, 6], [5, 6]]

private def witness86 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1), (3, 2)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 2)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2), (1, 1), (3, 3), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1), (3, 3), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 3), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(3, 2), (5, 2), (2, 2), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled86 : Vector Nat 10 := #v[0, 0, 55, 48, 94, 55, 55, 47, 47, 7]

private def vertices86 : Vector code86.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code86.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code86.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code86.extra 6))⟩]

private def edges86 : List (code86.Vertex × code86.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code86.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code86.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code86.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code86.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code86.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code86.extra 6))⟩, Sum.inl 5)]

private def code87 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 0, 1, 2, 0].get⟩

private def adj87 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 4], [3, 7, 8], [2, 6, 7], [2, 5, 9], [4, 5], [4, 9], [6, 8]]

private def witness87 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (3, 2), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1)]]

private def scaled87 : Vector Nat 10 := #v[0, 0, 16, 16, 32, 22, 12, 22, 10, 10]

private def vertices87 : Vector code87.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code87.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code87.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code87.extra 5))⟩]

private def edges87 : List (code87.Vertex × code87.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code87.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code87.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code87.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code87.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code87.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code87.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code87.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code88 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 1, 0, 0, 2].get⟩

private def adj88 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 5, 6], [2, 4, 8], [4, 7, 9], [2, 6], [5, 9], [6, 8]]

private def witness88 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled88 : Vector Nat 10 := #v[0, 0, 19, 16, 30, 25, 17, 6, 4, 3]

private def vertices88 : Vector code88.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code88.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code88.extra 6))⟩]

private def edges88 : List (code88.Vertex × code88.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code88.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code88.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code88.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code88.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code88.extra 6))⟩, Sum.inl 5)]

private def code89 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 1, 0, 1, 1].get⟩

private def adj89 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 5, 8], [2, 4, 9], [7, 8, 9], [2, 6], [4, 6], [5, 6]]

private def witness89 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled89 : Vector Nat 10 := #v[0, 0, 21, 16, 32, 27, 11, 6, 9, 2]

private def vertices89 : Vector code89.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code89.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code89.extra 6))⟩]

private def edges89 : List (code89.Vertex × code89.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code89.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code89.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code89.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code89.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code89.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 305, 576, 592, 832, 851, 1104],
  [32, 305, 576, 592, 833, 849, 1105],
  [32, 305, 576, 592, 833, 850, 1104],
  [32, 305, 576, 593, 832, 848, 1106],
  [32, 305, 576, 593, 832, 849, 1105]
]

macro "mostafaReplayScoreK6From0085To0090" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code85 adj85 witness85 scaled85 2 vertices85 edges85 [32, 305, 576, 592, 832, 851, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code86 adj86 witness86 scaled86 6 vertices86 edges86 [32, 305, 576, 592, 833, 849, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code87 adj87 witness87 scaled87 2 vertices87 edges87 [32, 305, 576, 592, 833, 850, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code88 adj88 witness88 scaled88 2 vertices88 edges88 [32, 305, 576, 593, 832, 848, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code89 adj89 witness89 scaled89 2 vertices89 edges89 [32, 305, 576, 593, 832, 849, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0085To0090
