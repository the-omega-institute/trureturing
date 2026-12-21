/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0085To0090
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
