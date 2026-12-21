/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6RowsFrom0000To0030
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for 30 six-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK6From0000To0005

private def code0 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 0, 0, 4].get⟩

private def adj0 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 4, 5], [3, 5, 6], [3, 4, 9], [4, 7], [6, 8], [7, 9], [5, 8]]

private def witness0 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled0 : Vector Nat 10 := #v[0, 0, 30, 36, 20, 20, 12, 4, 4, 12]

private def vertices0 : Vector code0.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code0.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code0.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code0.extra 6))⟩, Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code0.extra 6))⟩]

private def edges0 : List (code0.Vertex × code0.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code0.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code0.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code0.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code0.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code0.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code0.extra 6))⟩, Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code0.extra 6))⟩), (Sum.inr ⟨6, (⟨3, by decide⟩ : Fin (code0.extra 6))⟩, Sum.inl 5)]

private def code1 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 0, 1, 3].get⟩

private def adj1 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 4, 5], [3, 6, 7], [3, 6, 9], [4, 5], [4, 8], [7, 9], [5, 8]]

private def witness1 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(4, 2), (4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (3, 3), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1 : Vector Nat 10 := #v[0, 0, 90, 115, 61, 61, 7, 23, 10, 23]

private def vertices1 : Vector code1.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code1.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code1.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code1.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code1.extra 6))⟩]

private def edges1 : List (code1.Vertex × code1.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code1.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code1.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code1.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code1.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code1.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code1.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code1.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code1.extra 6))⟩, Sum.inl 5)]

private def code2 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 0, 2, 2].get⟩

private def adj2 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 4, 5], [3, 6, 8], [3, 7, 9], [4, 7], [5, 6], [4, 9], [5, 8]]

private def witness2 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled2 : Vector Nat 10 := #v[0, 0, 30, 38, 20, 20, 3, 3, 3, 3]

private def vertices2 : Vector code2.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code2.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code2.extra 6))⟩]

private def edges2 : List (code2.Vertex × code2.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code2.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code2.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code2.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code2.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code2.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code2.extra 6))⟩, Sum.inl 5)]

private def code3 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 1, 0, 3].get⟩

private def adj3 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 4, 6], [3, 5, 7], [4, 6, 9], [3, 5], [4, 8], [7, 9], [5, 8]]

private def witness3 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(4, 2), (4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled3 : Vector Nat 10 := #v[0, 0, 30, 38, 28, 16, 8, 10, 2, 4]

private def vertices3 : Vector code3.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code3.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code3.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code3.extra 6))⟩]

private def edges3 : List (code3.Vertex × code3.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code3.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code3.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code3.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code3.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code3.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code3.extra 6))⟩, Sum.inl 5)]

private def code4 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 1, 1, 2].get⟩

private def adj4 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 4, 6], [3, 7, 8], [6, 7, 9], [3, 5], [4, 5], [4, 9], [5, 8]]

private def witness4 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled4 : Vector Nat 10 := #v[0, 0, 30, 39, 23, 11, 12, 2, 6, 3]

private def vertices4 : Vector code4.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code4.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code4.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code4.extra 6))⟩]

private def edges4 : List (code4.Vertex × code4.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code4.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code4.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code4.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code4.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code4.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code4.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 288, 560, 832, 848, 1104, 1108],
  [32, 288, 560, 832, 848, 1105, 1107],
  [32, 288, 560, 832, 848, 1106, 1106],
  [32, 288, 560, 832, 849, 1104, 1107],
  [32, 288, 560, 832, 849, 1105, 1106]
]

macro "mostafaReplayScoreK6From0000To0005" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code0 adj0 witness0 scaled0 2 vertices0 edges0 [32, 288, 560, 832, 848, 1104, 1108]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code1 adj1 witness1 scaled1 6 vertices1 edges1 [32, 288, 560, 832, 848, 1105, 1107]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code2 adj2 witness2 scaled2 2 vertices2 edges2 [32, 288, 560, 832, 848, 1106, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code3 adj3 witness3 scaled3 2 vertices3 edges3 [32, 288, 560, 832, 849, 1104, 1107]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code4 adj4 witness4 scaled4 2 vertices4 edges4 [32, 288, 560, 832, 849, 1105, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0000To0005

namespace ScoreK6From0005To0010

private def code5 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 2, 0, 2].get⟩

private def adj5 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 4, 6], [3, 5, 8], [4, 7, 9], [3, 7], [5, 6], [4, 9], [5, 8]]

private def witness5 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled5 : Vector Nat 10 := #v[0, 0, 30, 40, 28, 13, 8, 4, 5, 2]

private def vertices5 : Vector code5.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code5.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code5.extra 6))⟩]

private def edges5 : List (code5.Vertex × code5.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code5.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code5.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code5.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code5.extra 6))⟩, Sum.inl 5)]

private def code6 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 2, 1, 1].get⟩

private def adj6 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 4, 6], [3, 8, 9], [7, 8, 9], [3, 7], [5, 6], [4, 5], [4, 5]]

private def witness6 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 3), (1, 1), (1, 1)], #v[(5, 3), (5, 3), (4, 3), (3, 3), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (3, 3), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2), (0, 1)]]

private def scaled6 : Vector Nat 10 := #v[0, 0, 90, 122, 73, 25, 34, 20, 13, 13]

private def vertices6 : Vector code6.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code6.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code6.extra 6))⟩]

private def edges6 : List (code6.Vertex × code6.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code6.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code6.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code6.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code6.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code6.extra 6))⟩, Sum.inl 5)]

private def code7 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 1, 1, 0, 2].get⟩

private def adj7 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 6, 7], [5, 6, 8], [4, 7, 9], [3, 4], [3, 5], [4, 9], [5, 8]]

private def witness7 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled7 : Vector Nat 10 := #v[0, 0, 30, 38, 16, 16, 16, 16, 2, 2]

private def vertices7 : Vector code7.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code7.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code7.extra 6))⟩]

private def edges7 : List (code7.Vertex × code7.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code7.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code7.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code7.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code7.extra 6))⟩, Sum.inl 5)]

private def code8 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 1, 1, 1, 1].get⟩

private def adj8 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 3], [2, 6, 7], [6, 8, 9], [7, 8, 9], [3, 4], [3, 5], [4, 5], [4, 5]]

private def witness8 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 2), (5, 2)], #v[(2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 2), (5, 2)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 2)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2), (1, 1), (3, 3), (1, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1), (3, 3), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (3, 3), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 2), (5, 2), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled8 : Vector Nat 10 := #v[0, 0, 90, 118, 43, 43, 50, 50, 7, 7]

private def vertices8 : Vector code8.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code8.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code8.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code8.extra 6))⟩]

private def edges8 : List (code8.Vertex × code8.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code8.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code8.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code8.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code8.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code8.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code8.extra 6))⟩, Sum.inl 5)]

private def code9 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 0, 0, 3].get⟩

private def adj9 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 5, 6], [3, 5, 7], [3, 4, 9], [2, 3], [4, 8], [7, 9], [5, 8]]

private def witness9 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (6, 2), (5, 2), (3, 2), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled9 : Vector Nat 10 := #v[0, 0, 30, 40, 17, 17, 36, 7, 2, 7]

private def vertices9 : Vector code9.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code9.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code9.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code9.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code9.extra 6))⟩]

private def edges9 : List (code9.Vertex × code9.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code9.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code9.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code9.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code9.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code9.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code9.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code9.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code9.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 288, 560, 832, 850, 1104, 1106],
  [32, 288, 560, 832, 850, 1105, 1105],
  [32, 288, 560, 833, 849, 1104, 1106],
  [32, 288, 560, 833, 849, 1105, 1105],
  [32, 288, 561, 832, 848, 1104, 1107]
]

macro "mostafaReplayScoreK6From0005To0010" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code5 adj5 witness5 scaled5 2 vertices5 edges5 [32, 288, 560, 832, 850, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code6 adj6 witness6 scaled6 6 vertices6 edges6 [32, 288, 560, 832, 850, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code7 adj7 witness7 scaled7 2 vertices7 edges7 [32, 288, 560, 833, 849, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code8 adj8 witness8 scaled8 6 vertices8 edges8 [32, 288, 560, 833, 849, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code9 adj9 witness9 scaled9 2 vertices9 edges9 [32, 288, 561, 832, 848, 1104, 1107]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0005To0010

namespace ScoreK6From0010To0015

private def code10 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 0, 1, 2].get⟩

private def adj10 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 5, 6], [3, 7, 8], [3, 7, 9], [2, 3], [4, 5], [4, 9], [5, 8]]

private def witness10 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (5, 1)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (3, 1)], #v[(5, 2), (5, 2), (4, 2), (2, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled10 : Vector Nat 10 := #v[0, 0, 30, 41, 17, 17, 36, 1, 2, 2]

private def vertices10 : Vector code10.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code10.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code10.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code10.extra 6))⟩]

private def edges10 : List (code10.Vertex × code10.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code10.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code10.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code10.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code10.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code10.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code10.extra 6))⟩, Sum.inl 5)]

private def code11 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 1, 0, 2].get⟩

private def adj11 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 6, 7], [3, 5, 8], [4, 7, 9], [2, 3], [3, 5], [4, 9], [5, 8]]

private def witness11 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 3)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 2)], #v[(5, 2), (5, 2), (4, 2), (2, 2), (1, 1), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1), (0, 1), (3, 3), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (2, 2), (3, 1), (3, 3), (0, 1), (1, 1)], #v[(6, 3), (6, 3), (5, 3), (3, 3), (2, 2), (1, 1), (4, 3), (2, 1), (1, 1), (0, 1)]]

private def scaled11 : Vector Nat 10 := #v[0, 0, 90, 125, 72, 36, 108, 25, 13, 5]

private def vertices11 : Vector code11.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code11.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code11.extra 6))⟩]

private def edges11 : List (code11.Vertex × code11.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code11.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code11.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code11.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code11.extra 6))⟩, Sum.inl 5)]

private def code12 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 1, 1, 1].get⟩

private def adj12 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 6, 7], [3, 8, 9], [7, 8, 9], [2, 3], [3, 5], [4, 5], [4, 5]]

private def witness12 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 2), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (0, 1), (3, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled12 : Vector Nat 10 := #v[0, 0, 30, 42, 21, 5, 36, 10, 1, 1]

private def vertices12 : Vector code12.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code12.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code12.extra 6))⟩]

private def edges12 : List (code12.Vertex × code12.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code12.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code12.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code12.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code12.extra 6))⟩, Sum.inl 5)]

private def code13 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 2, 0, 0, 0, 2].get⟩

private def adj13 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 5, 7], [3, 5, 8], [3, 4, 9], [2, 7], [3, 6], [4, 9], [5, 8]]

private def witness13 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (6, 1)], #v[(2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (6, 1)], #v[(1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (5, 1)], #v[(4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (2, 2), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (6, 1), (5, 1), (2, 1), (2, 2), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled13 : Vector Nat 10 := #v[0, 0, 30, 40, 13, 13, 36, 40, 1, 1]

private def vertices13 : Vector code13.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code13.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code13.extra 6))⟩]

private def edges13 : List (code13.Vertex × code13.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code13.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code13.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code13.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code13.extra 6))⟩, Sum.inl 5)]

private def code14 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 0, 2, 0, 0, 1, 1].get⟩

private def adj14 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 6], [4, 5, 7], [3, 8, 9], [3, 8, 9], [2, 7], [3, 6], [4, 5], [4, 5]]

private def witness14 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 2)], #v[(2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 2)], #v[(1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (5, 2)], #v[(4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (2, 3), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 2), (4, 2)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 2)], #v[(6, 2), (6, 2), (5, 2), (2, 2), (1, 1), (1, 1), (4, 2), (3, 2), (0, 1), (2, 2)], #v[(6, 2), (6, 2), (5, 2), (2, 2), (1, 1), (1, 1), (4, 2), (3, 2), (2, 2), (0, 1)]]

private def scaled14 : Vector Nat 10 := #v[0, 0, 90, 122, 39, 39, 108, 120, 2, 2]

private def vertices14 : Vector code14.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code14.extra 6))⟩]

private def edges14 : List (code14.Vertex × code14.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code14.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code14.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code14.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 288, 561, 832, 848, 1105, 1106],
  [32, 288, 561, 832, 849, 1104, 1106],
  [32, 288, 561, 832, 849, 1105, 1105],
  [32, 288, 562, 832, 848, 1104, 1106],
  [32, 288, 562, 832, 848, 1105, 1105]
]

macro "mostafaReplayScoreK6From0010To0015" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code10 adj10 witness10 scaled10 2 vertices10 edges10 [32, 288, 561, 832, 848, 1105, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code11 adj11 witness11 scaled11 6 vertices11 edges11 [32, 288, 561, 832, 849, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code12 adj12 witness12 scaled12 2 vertices12 edges12 [32, 288, 561, 832, 849, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code13 adj13 witness13 scaled13 2 vertices13 edges13 [32, 288, 562, 832, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code14 adj14 witness14 scaled14 6 vertices14 edges14 [32, 288, 562, 832, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0010To0015

namespace ScoreK6From0015To0020

private def code15 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 0, 0, 3].get⟩

private def adj15 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2], [2, 5, 6], [4, 6, 7], [4, 5, 9], [5, 8], [7, 9], [6, 8]]

private def witness15 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled15 : Vector Nat 10 := #v[0, 0, 40, 16, 40, 17, 17, 7, 2, 7]

private def vertices15 : Vector code15.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code15.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code15.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code15.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code15.extra 6))⟩]

private def edges15 : List (code15.Vertex × code15.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code15.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code15.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code15.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code15.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code15.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code15.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code15.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code15.extra 6))⟩, Sum.inl 5)]

private def code16 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 0, 1, 2].get⟩

private def adj16 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2], [2, 5, 6], [4, 7, 8], [4, 7, 9], [5, 6], [5, 9], [6, 8]]

private def witness16 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled16 : Vector Nat 10 := #v[0, 0, 40, 16, 41, 17, 17, 1, 2, 2]

private def vertices16 : Vector code16.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code16.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code16.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code16.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code16.extra 6))⟩]

private def edges16 : List (code16.Vertex × code16.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code16.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code16.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code16.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code16.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code16.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code16.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code16.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code16.extra 6))⟩, Sum.inl 5)]

private def code17 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 1, 0, 2].get⟩

private def adj17 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2], [2, 5, 7], [4, 6, 8], [5, 7, 9], [4, 6], [5, 9], [6, 8]]

private def witness17 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 3)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (2, 2), (3, 3), (0, 1), (1, 1)], #v[(5, 3), (6, 3), (4, 3), (5, 3), (3, 3), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled17 : Vector Nat 10 := #v[0, 0, 120, 48, 125, 72, 36, 25, 13, 5]

private def vertices17 : Vector code17.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code17.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code17.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code17.extra 6))⟩]

private def edges17 : List (code17.Vertex × code17.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code17.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code17.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code17.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code17.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code17.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code17.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code17.extra 6))⟩, Sum.inl 5)]

private def code18 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 1, 1, 1].get⟩

private def adj18 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2], [2, 5, 7], [4, 8, 9], [7, 8, 9], [4, 6], [5, 6], [5, 6]]

private def witness18 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled18 : Vector Nat 10 := #v[0, 0, 40, 16, 42, 21, 5, 10, 1, 1]

private def vertices18 : Vector code18.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code18.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code18.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code18.extra 6))⟩]

private def edges18 : List (code18.Vertex × code18.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code18.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code18.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code18.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code18.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code18.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code18.extra 6))⟩, Sum.inl 5)]

private def code19 : Code 6 7 := ⟨#v[0, 1, 2, 3, 3, 4, 4].get, #v[2, 2, 3, 4, 5, 5, 5].get, #v[0, 1, 1, 0, 0, 0, 2].get⟩

private def adj19 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 7], [1, 2], [5, 6, 7], [4, 6, 8], [4, 5, 9], [2, 4], [5, 9], [6, 8]]

private def witness19 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (3, 1), (6, 1), (6, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1)], #v[(5, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (1, 1)], #v[(5, 1), (6, 1), (4, 1), (5, 1), (2, 1), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled19 : Vector Nat 10 := #v[0, 0, 40, 16, 40, 13, 13, 40, 1, 1]

private def vertices19 : Vector code19.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code19.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code19.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code19.extra 6))⟩]

private def edges19 : List (code19.Vertex × code19.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code19.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code19.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code19.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code19.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code19.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code19.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 289, 560, 832, 848, 1104, 1107],
  [32, 289, 560, 832, 848, 1105, 1106],
  [32, 289, 560, 832, 849, 1104, 1106],
  [32, 289, 560, 832, 849, 1105, 1105],
  [32, 289, 561, 832, 848, 1104, 1106]
]

macro "mostafaReplayScoreK6From0015To0020" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code15 adj15 witness15 scaled15 2 vertices15 edges15 [32, 289, 560, 832, 848, 1104, 1107]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code16 adj16 witness16 scaled16 2 vertices16 edges16 [32, 289, 560, 832, 848, 1105, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code17 adj17 witness17 scaled17 6 vertices17 edges17 [32, 289, 560, 832, 849, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code18 adj18 witness18 scaled18 2 vertices18 edges18 [32, 289, 560, 832, 849, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code19 adj19 witness19 scaled19 2 vertices19 edges19 [32, 289, 561, 832, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0015To0020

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
