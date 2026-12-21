/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0100To0105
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

namespace ScoreK6From0100To0105

private def code100 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 1, 2, 0, 0, 0].get⟩

private def adj100 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 7, 8], [1, 4], [3, 5, 6], [4, 6, 7], [4, 5, 9], [2, 5], [2, 9], [6, 8]]

private def witness100 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1)]]

private def scaled100 : Vector Nat 10 := #v[0, 0, 20, 16, 28, 23, 16, 19, 7, 11]

private def vertices100 : Vector code100.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code100.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code100.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code100.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code100.extra 3))⟩]

private def edges100 : List (code100.Vertex × code100.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code100.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code100.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code100.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code100.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code100.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code100.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code100.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code100.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code101 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 0, 0, 0, 2].get⟩

private def adj101 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [5, 6, 7], [3, 4], [2, 4, 8], [2, 4, 9], [6, 9], [7, 8]]

private def witness101 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (2, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1)]]

private def scaled101 : Vector Nat 10 := #v[0, 0, 17, 16, 37, 28, 20, 20, 2, 2]

private def vertices101 : Vector code101.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code101.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code101.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code101.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code101.extra 6))⟩]

private def edges101 : List (code101.Vertex × code101.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code101.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code101.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code101.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code101.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code101.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code101.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code101.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code101.extra 6))⟩, Sum.inl 5)]

private def code102 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 0, 0, 1, 1].get⟩

private def adj102 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [5, 6, 8], [3, 4], [2, 4, 9], [2, 8, 9], [4, 7], [6, 7]]

private def witness102 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 2)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 2)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 2), (0, 1), (1, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 2), (5, 1), (2, 2), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled102 : Vector Nat 10 := #v[0, 0, 17, 16, 38, 28, 26, 8, 8, 1]

private def vertices102 : Vector code102.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code102.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code102.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code102.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code102.extra 6))⟩]

private def edges102 : List (code102.Vertex × code102.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code102.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code102.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code102.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code102.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code102.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code102.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code102.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code102.extra 6))⟩, Sum.inl 5)]

private def code103 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 0, 0, 2, 0].get⟩

private def adj103 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [5, 6, 8], [3, 4], [2, 4, 7], [2, 6, 9], [4, 9], [7, 8]]

private def witness103 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1)]]

private def scaled103 : Vector Nat 10 := #v[0, 0, 16, 16, 40, 28, 26, 8, 8, 4]

private def vertices103 : Vector code103.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code103.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code103.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code103.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code103.extra 5))⟩]

private def edges103 : List (code103.Vertex × code103.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code103.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code103.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code103.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code103.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code103.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code103.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code103.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code103.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code104 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 0, 1, 1, 0].get⟩

private def adj104 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [5, 8, 9], [3, 4], [2, 7, 8], [2, 6, 9], [4, 6], [4, 7]]

private def witness104 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 2), (1, 1), (6, 2), (4, 2), (5, 2), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (0, 1), (6, 2), (1, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (4, 1)], #v[(1, 1), (6, 2), (0, 1), (5, 2), (3, 2), (4, 2), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 2), (1, 1), (5, 2), (0, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (3, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled104 : Vector Nat 10 := #v[0, 0, 16, 16, 38, 28, 14, 14, 16, 16]

private def vertices104 : Vector code104.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code104.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code104.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code104.extra 5))⟩]

private def edges104 : List (code104.Vertex × code104.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code104.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code104.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code104.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code104.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code104.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code104.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 305, 577, 594, 832, 848, 1104],
  [32, 306, 576, 592, 832, 848, 1106],
  [32, 306, 576, 592, 832, 849, 1105],
  [32, 306, 576, 592, 832, 850, 1104],
  [32, 306, 576, 592, 833, 849, 1104]
]

macro "mostafaReplayScoreK6From0100To0105" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code100 adj100 witness100 scaled100 2 vertices100 edges100 [32, 305, 577, 594, 832, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code101 adj101 witness101 scaled101 2 vertices101 edges101 [32, 306, 576, 592, 832, 848, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code102 adj102 witness102 scaled102 2 vertices102 edges102 [32, 306, 576, 592, 832, 849, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code103 adj103 witness103 scaled103 2 vertices103 edges103 [32, 306, 576, 592, 832, 850, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code104 adj104 witness104 scaled104 2 vertices104 edges104 [32, 306, 576, 592, 833, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0100To0105
