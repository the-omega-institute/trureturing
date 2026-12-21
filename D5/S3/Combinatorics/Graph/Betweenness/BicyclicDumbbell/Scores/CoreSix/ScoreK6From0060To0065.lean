/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0060To0065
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
