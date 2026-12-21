/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0080To0085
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
