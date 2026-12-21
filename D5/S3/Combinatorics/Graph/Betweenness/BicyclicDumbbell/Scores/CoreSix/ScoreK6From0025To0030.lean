/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0025To0030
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

namespace ScoreK6From0025To0030

private def code25 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 5].get, #v[2, 3, 3, 4, 4, 5, 5].get, #v[0, 0, 0, 0, 0, 0, 4].get⟩

private def adj25 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 4], [2, 3, 5], [4, 6, 9], [5, 7], [6, 8], [7, 9], [5, 8]]

private def witness25 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled25 : Vector Nat 10 := #v[0, 0, 8, 8, 20, 21, 6, 1, 1, 6]

private def vertices25 : Vector code25.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code25.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code25.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code25.extra 6))⟩, Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code25.extra 6))⟩]

private def edges25 : List (code25.Vertex × code25.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inl 5), (Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code25.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code25.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code25.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code25.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code25.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code25.extra 6))⟩, Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code25.extra 6))⟩), (Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code25.extra 6))⟩, Sum.inl 5)]

private def code26 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 5].get, #v[2, 3, 3, 4, 4, 5, 5].get, #v[0, 0, 0, 0, 0, 1, 3].get⟩

private def adj26 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 4], [2, 3, 6], [6, 7, 9], [4, 5], [5, 8], [7, 9], [5, 8]]

private def witness26 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (6, 2), (5, 2), (5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled26 : Vector Nat 10 := #v[0, 0, 16, 16, 40, 37, 40, 7, 1, 7]

private def vertices26 : Vector code26.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code26.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code26.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code26.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code26.extra 6))⟩]

private def edges26 : List (code26.Vertex × code26.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code26.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code26.extra 5))⟩, Sum.inl 5), (Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code26.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code26.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code26.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code26.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code26.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code26.extra 6))⟩, Sum.inl 5)]

private def code27 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 5].get, #v[2, 3, 3, 4, 4, 5, 5].get, #v[0, 0, 0, 0, 1, 0, 3].get⟩

private def adj27 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 6], [2, 5, 6], [4, 7, 9], [3, 4], [5, 8], [7, 9], [5, 8]]

private def witness27 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (4, 2), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (3, 2), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 2), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (5, 2), (3, 1), (4, 2), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (6, 4), (4, 2), (5, 4), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (5, 2), (3, 1), (4, 2), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled27 : Vector Nat 10 := #v[0, 0, 52, 36, 84, 74, 20, 14, 2, 14]

private def vertices27 : Vector code27.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code27.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code27.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code27.extra 6))⟩]

private def edges27 : List (code27.Vertex × code27.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inl 4), (Sum.inl 4, Sum.inl 5), (Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code27.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code27.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code27.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code27.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code27.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code27.extra 6))⟩, Sum.inl 5)]

private def code28 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 5].get, #v[2, 3, 3, 4, 4, 5, 5].get, #v[0, 0, 1, 0, 0, 0, 3].get⟩

private def adj28 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 4, 6], [2, 3, 5], [4, 7, 9], [2, 3], [5, 8], [7, 9], [5, 8]]

private def witness28 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 2), (1, 1), (3, 2), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 2), (0, 1), (2, 2), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 2), (0, 1), (4, 2), (5, 4), (4, 2)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (5, 2), (4, 2), (4, 2), (3, 2), (2, 2), (5, 4), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 2), (2, 2), (1, 1), (0, 1)]]

private def scaled28 : Vector Nat 10 := #v[0, 0, 42, 42, 88, 74, 8, 14, 2, 14]

private def vertices28 : Vector code28.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code28.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code28.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code28.extra 6))⟩]

private def edges28 : List (code28.Vertex × code28.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inl 5), (Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code28.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code28.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code28.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code28.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code28.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code28.extra 6))⟩, Sum.inl 5)]

private def code29 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 5].get, #v[2, 3, 3, 4, 4, 5, 5].get, #v[0, 1, 0, 0, 0, 0, 3].get⟩

private def adj29 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 5], [2, 4, 6], [5, 7, 9], [6, 8], [7, 9], [6, 8]]

private def witness29 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (6, 2), (4, 2), (5, 2), (4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled29 : Vector Nat 10 := #v[0, 0, 16, 16, 28, 40, 37, 7, 1, 7]

private def vertices29 : Vector code29.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code29.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code29.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code29.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code29.extra 6))⟩]

private def edges29 : List (code29.Vertex × code29.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code29.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code29.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inl 5), (Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code29.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code29.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code29.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code29.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code29.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code29.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 304, 560, 576, 832, 1104, 1364],
  [32, 304, 560, 576, 832, 1105, 1363],
  [32, 304, 560, 576, 833, 1104, 1363],
  [32, 304, 561, 576, 832, 1104, 1363],
  [32, 305, 560, 576, 832, 1104, 1363]
]

macro "mostafaReplayScoreK6From0025To0030" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code25 adj25 witness25 scaled25 1 vertices25 edges25 [32, 304, 560, 576, 832, 1104, 1364]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code26 adj26 witness26 scaled26 2 vertices26 edges26 [32, 304, 560, 576, 832, 1105, 1363]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code27 adj27 witness27 scaled27 4 vertices27 edges27 [32, 304, 560, 576, 833, 1104, 1363]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code28 adj28 witness28 scaled28 4 vertices28 edges28 [32, 304, 561, 576, 832, 1104, 1363]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code29 adj29 witness29 scaled29 2 vertices29 edges29 [32, 305, 560, 576, 832, 1104, 1363]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0025To0030
