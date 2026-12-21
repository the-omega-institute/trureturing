/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0120To0125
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

namespace ScoreK6From0120To0125

private def code120 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 2, 0, 0, 0, 0, 1].get⟩

private def adj120 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 7, 8], [2, 6], [6, 7, 8], [4, 5], [3, 5, 9], [3, 5, 9], [7, 8]]

private def witness120 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (7, 2), (2, 1), (6, 2), (4, 2), (5, 2), (3, 1), (3, 1), (4, 2)], #v[(1, 1), (0, 1), (6, 2), (1, 1), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (0, 1), (5, 2), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (5, 2), (0, 1), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 2), (3, 2), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 3), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 3), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (5, 2), (2, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1)]]

private def scaled120 : Vector Nat 10 := #v[0, 48, 0, 86, 48, 110, 84, 57, 57, 2]

private def vertices120 : Vector code120.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code120.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code120.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code120.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code120.extra 6))⟩]

private def edges120 : List (code120.Vertex × code120.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code120.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code120.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code120.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code120.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code120.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code120.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code120.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code120.extra 6))⟩, Sum.inl 5)]

private def code121 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 2, 0, 0, 0, 1, 0].get⟩

private def adj121 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 7, 8], [2, 6], [6, 7, 9], [4, 5], [3, 5, 8], [3, 7, 9], [5, 8]]

private def witness121 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled121 : Vector Nat 10 := #v[0, 16, 0, 28, 16, 37, 28, 28, 7, 4]

private def vertices121 : Vector code121.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code121.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code121.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code121.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code121.extra 5))⟩]

private def edges121 : List (code121.Vertex × code121.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code121.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code121.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code121.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code121.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code121.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code121.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code121.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code121.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code122 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 2, 0, 1, 0, 0, 0].get⟩

private def adj122 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 7, 9], [2, 6], [6, 7, 8], [4, 5], [3, 5, 8], [5, 7, 9], [3, 8]]

private def witness122 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled122 : Vector Nat 10 := #v[0, 16, 0, 29, 16, 36, 28, 27, 9, 3]

private def vertices122 : Vector code122.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code122.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code122.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code122.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩]

private def edges122 : List (code122.Vertex × code122.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code122.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code122.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code122.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code122.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code122.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code122.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code123 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 3, 0, 0, 0, 0, 0].get⟩

private def adj123 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 7, 8], [2, 6], [7, 8, 9], [4, 9], [3, 5, 8], [3, 5, 7], [5, 6]]

private def witness123 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (8, 2), (2, 1), (7, 2), (4, 2), (6, 2), (3, 1), (3, 1), (5, 2)], #v[(1, 1), (0, 1), (7, 2), (1, 1), (6, 2), (3, 2), (5, 2), (2, 1), (2, 1), (4, 2)], #v[(8, 2), (7, 2), (0, 1), (6, 2), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1)], #v[(2, 1), (1, 1), (6, 2), (0, 1), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (3, 2)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1)], #v[(4, 2), (3, 2), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled123 : Vector Nat 10 := #v[0, 16, 0, 28, 16, 40, 28, 15, 15, 36]

private def vertices123 : Vector code123.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code123.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code123.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code123.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code123.extra 1))⟩]

private def edges123 : List (code123.Vertex × code123.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code123.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code123.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code123.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code123.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code123.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code123.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code123.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code123.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code124 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[2, 2, 0, 0, 0, 0, 0].get⟩

private def adj124 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 4], [3, 8, 9], [2, 7], [7, 8, 9], [5, 6], [4, 6, 9], [4, 6, 8]]

private def witness124 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (8, 2), (2, 1), (3, 1), (7, 2), (5, 2), (6, 2), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (7, 2), (1, 1), (2, 1), (6, 2), (4, 2), (5, 2), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (0, 1), (6, 2), (5, 2), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (6, 2), (0, 1), (1, 1), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 2), (1, 1), (0, 1), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (4, 2), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 2), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled124 : Vector Nat 10 := #v[0, 16, 0, 28, 36, 16, 36, 28, 16, 16]

private def vertices124 : Vector code124.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code124.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code124.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code124.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code124.extra 1))⟩, Sum.inl 4, Sum.inl 5]

private def edges124 : List (code124.Vertex × code124.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code124.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code124.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code124.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code124.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code124.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code124.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code124.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code124.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

def keys : List (List Nat) := [
  [33, 306, 576, 592, 832, 848, 1105],
  [33, 306, 576, 592, 832, 849, 1104],
  [33, 306, 576, 593, 832, 848, 1104],
  [33, 307, 576, 592, 832, 848, 1104],
  [34, 306, 576, 592, 832, 848, 1104]
]

macro "mostafaReplayScoreK6From0120To0125" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code120 adj120 witness120 scaled120 6 vertices120 edges120 [33, 306, 576, 592, 832, 848, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code121 adj121 witness121 scaled121 2 vertices121 edges121 [33, 306, 576, 592, 832, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code122 adj122 witness122 scaled122 2 vertices122 edges122 [33, 306, 576, 593, 832, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code123 adj123 witness123 scaled123 2 vertices123 edges123 [33, 307, 576, 592, 832, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code124 adj124 witness124 scaled124 2 vertices124 edges124 [34, 306, 576, 592, 832, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0120To0125
