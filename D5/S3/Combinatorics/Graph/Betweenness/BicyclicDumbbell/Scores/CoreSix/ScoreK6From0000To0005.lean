/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0000To0005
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
