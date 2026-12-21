/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0055To0060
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
