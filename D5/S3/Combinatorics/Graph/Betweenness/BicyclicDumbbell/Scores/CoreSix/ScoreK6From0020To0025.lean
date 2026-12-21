/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0020To0025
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

namespace ScoreK6From0020To0025

private def code20 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 1, 1, 0, 0, 1, 1].get⟩

private def adj20 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 7], [1, 2], [5, 6, 7], [4, 8, 9], [4, 8, 9], [2, 4], [5, 6], [5, 6]]

private def witness20 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 2)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 2)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (2, 3), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 3), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 2)], #v[(5, 2), (6, 2), (4, 2), (5, 2), (2, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 2)], #v[(5, 2), (6, 2), (4, 2), (5, 2), (2, 2), (1, 1), (1, 1), (3, 2), (2, 2), (0, 1)]]

private def scaled20 : Vector Nat 10 := #v[0, 0, 120, 48, 122, 39, 39, 120, 2, 2]

private def vertices20 : Vector code20.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code20.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code20.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code20.extra 6))⟩]

private def edges20 : List (code20.Vertex × code20.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code20.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code20.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code20.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code20.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code20.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code20.extra 6))⟩, Sum.inl 5)]

private def code21 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 2, 0, 0, 0, 0, 2].get⟩

private def adj21 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 5], [2, 6, 7], [2, 3], [4, 7, 8], [4, 6, 9], [6, 9], [7, 8]]

private def witness21 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(4, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 2), (0, 1), (1, 1)], #v[(4, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (1, 1), (0, 1)]]

private def scaled21 : Vector Nat 10 := #v[0, 0, 46, 16, 40, 28, 13, 13, 1, 1]

private def vertices21 : Vector code21.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code21.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code21.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code21.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code21.extra 6))⟩]

private def edges21 : List (code21.Vertex × code21.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code21.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code21.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code21.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code21.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code21.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code21.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code21.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code21.extra 6))⟩, Sum.inl 5)]

private def code22 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 2, 0, 0, 0, 1, 1].get⟩

private def adj22 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 5], [2, 6, 7], [2, 3], [4, 8, 9], [4, 8, 9], [6, 7], [6, 7]]

private def witness22 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (6, 2), (6, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (5, 2), (5, 2)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (4, 2), (4, 2)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 3), (1, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 3), (0, 1), (1, 1), (1, 1)], #v[(4, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (0, 1), (2, 2)], #v[(4, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (2, 2), (0, 1)]]

private def scaled22 : Vector Nat 10 := #v[0, 0, 138, 48, 122, 84, 39, 39, 2, 2]

private def vertices22 : Vector code22.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code22.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code22.extra 6))⟩]

private def edges22 : List (code22.Vertex × code22.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code22.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code22.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code22.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code22.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code22.extra 6))⟩, Sum.inl 5)]

private def code23 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[1, 1, 0, 0, 0, 0, 2].get⟩

private def adj23 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 4, 5], [2, 3], [3, 6, 7], [5, 7, 8], [5, 6, 9], [6, 9], [7, 8]]

private def witness23 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1)]]

private def scaled23 : Vector Nat 10 := #v[0, 16, 0, 48, 16, 40, 13, 13, 1, 1]

private def vertices23 : Vector code23.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code23.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code23.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code23.extra 6))⟩]

private def edges23 : List (code23.Vertex × code23.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code23.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code23.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code23.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code23.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code23.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code23.extra 6))⟩, Sum.inl 5)]

private def code24 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[1, 1, 0, 0, 0, 1, 1].get⟩

private def adj24 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 4, 5], [2, 3], [3, 6, 7], [5, 8, 9], [5, 8, 9], [6, 7], [6, 7]]

private def witness24 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 3), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 3), (0, 1), (1, 1), (1, 1)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (1, 1), (2, 2), (0, 1)]]

private def scaled24 : Vector Nat 10 := #v[0, 48, 0, 144, 48, 122, 39, 39, 2, 2]

private def vertices24 : Vector code24.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code24.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code24.extra 6))⟩]

private def edges24 : List (code24.Vertex × code24.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code24.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code24.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code24.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code24.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code24.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 289, 561, 832, 848, 1105, 1105],
  [32, 290, 560, 832, 848, 1104, 1106],
  [32, 290, 560, 832, 848, 1105, 1105],
  [33, 289, 560, 832, 848, 1104, 1106],
  [33, 289, 560, 832, 848, 1105, 1105]
]

macro "mostafaReplayScoreK6From0020To0025" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code20 adj20 witness20 scaled20 6 vertices20 edges20 [32, 289, 561, 832, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code21 adj21 witness21 scaled21 2 vertices21 edges21 [32, 290, 560, 832, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code22 adj22 witness22 scaled22 6 vertices22 edges22 [32, 290, 560, 832, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code23 adj23 witness23 scaled23 2 vertices23 edges23 [33, 289, 560, 832, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code24 adj24 witness24 scaled24 6 vertices24 edges24 [33, 289, 560, 832, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0020To0025
