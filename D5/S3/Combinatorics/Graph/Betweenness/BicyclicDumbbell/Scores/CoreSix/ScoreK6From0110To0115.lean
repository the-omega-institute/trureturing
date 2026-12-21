/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0110To0115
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

namespace ScoreK6From0110To0115

private def code110 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 3, 0, 0, 0, 0, 1].get⟩

private def adj110 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [6, 7, 8], [3, 8], [2, 4, 9], [2, 4, 9], [4, 5], [6, 7]]

private def witness110 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 2), (1, 1), (6, 2), (3, 2), (5, 2), (2, 1), (2, 1), (4, 2), (3, 2)], #v[(7, 2), (0, 1), (6, 2), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 2)], #v[(1, 1), (6, 2), (0, 1), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (3, 2), (2, 2)], #v[(6, 2), (1, 1), (5, 2), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 2)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 3), (2, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 3), (0, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2)], #v[(3, 2), (6, 2), (2, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1)]]

private def scaled110 : Vector Nat 10 := #v[0, 0, 50, 48, 122, 84, 51, 51, 108, 2]

private def vertices110 : Vector code110.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code110.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code110.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code110.extra 1))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code110.extra 6))⟩]

private def edges110 : List (code110.Vertex × code110.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code110.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code110.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code110.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code110.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code110.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code110.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code110.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code110.extra 6))⟩, Sum.inl 5)]

private def code111 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 3, 0, 0, 0, 1, 0].get⟩

private def adj111 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [6, 8, 9], [3, 8], [2, 4, 7], [2, 6, 9], [4, 5], [4, 7]]

private def witness111 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 1), (1, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1)], #v[(7, 1), (0, 1), (6, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (3, 1), (5, 1)], #v[(1, 1), (6, 1), (0, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1)], #v[(6, 1), (1, 1), (5, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (3, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2)], #v[(2, 1), (6, 2), (1, 1), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (3, 2), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (0, 1)]]

private def scaled111 : Vector Nat 10 := #v[0, 0, 16, 16, 41, 28, 25, 5, 36, 5]

private def vertices111 : Vector code111.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code111.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code111.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code111.extra 1))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code111.extra 5))⟩]

private def edges111 : List (code111.Vertex × code111.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code111.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code111.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code111.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code111.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code111.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code111.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code111.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code111.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code112 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 3, 0, 1, 0, 0, 0].get⟩

private def adj112 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 9], [1, 5], [6, 7, 8], [3, 8], [2, 4, 7], [4, 6, 9], [4, 5], [2, 7]]

private def witness112 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 1), (1, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 2), (4, 1), (2, 1)], #v[(7, 1), (0, 1), (6, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1)], #v[(1, 1), (6, 1), (0, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 2), (3, 1), (1, 1)], #v[(6, 1), (1, 1), (5, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2)], #v[(3, 2), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1)], #v[(2, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (3, 1), (0, 1)]]

private def scaled112 : Vector Nat 10 := #v[0, 0, 17, 16, 40, 28, 22, 11, 36, 2]

private def vertices112 : Vector code112.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code112.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code112.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code112.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩]

private def edges112 : List (code112.Vertex × code112.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code112.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code112.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code112.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code112.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code112.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code112.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code113 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 4, 0, 0, 0, 0, 0].get⟩

private def adj113 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [6, 7, 9], [3, 8], [2, 4, 7], [2, 4, 6], [5, 9], [4, 8]]

private def witness113 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (8, 2), (1, 1), (7, 2), (3, 2), (6, 2), (2, 1), (2, 1), (5, 2), (4, 2)], #v[(8, 2), (0, 1), (7, 2), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1)], #v[(1, 1), (7, 2), (0, 1), (6, 2), (2, 2), (5, 2), (1, 1), (1, 1), (4, 2), (3, 2)], #v[(7, 2), (1, 1), (6, 2), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1)], #v[(3, 2), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(6, 2), (2, 1), (5, 2), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1)], #v[(2, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1)], #v[(2, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 2), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled113 : Vector Nat 10 := #v[0, 0, 16, 16, 40, 28, 12, 12, 36, 40]

private def vertices113 : Vector code113.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code113.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code113.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code113.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code113.extra 1))⟩]

private def edges113 : List (code113.Vertex × code113.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code113.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code113.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code113.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code113.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code113.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code113.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code113.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code113.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code114 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 1, 0, 0, 0, 0, 2].get⟩

private def adj114 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 7], [2, 5], [4, 6, 7], [3, 5, 8], [3, 5, 9], [6, 9], [7, 8]]

private def witness114 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1)]]

private def scaled114 : Vector Nat 10 := #v[0, 16, 0, 29, 16, 29, 21, 21, 2, 2]

private def vertices114 : Vector code114.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code114.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code114.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code114.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code114.extra 6))⟩]

private def edges114 : List (code114.Vertex × code114.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code114.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code114.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code114.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code114.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code114.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code114.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code114.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code114.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 307, 576, 592, 832, 848, 1105],
  [32, 307, 576, 592, 832, 849, 1104],
  [32, 307, 576, 593, 832, 848, 1104],
  [32, 308, 576, 592, 832, 848, 1104],
  [33, 305, 576, 592, 832, 848, 1106]
]

macro "mostafaReplayScoreK6From0110To0115" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code110 adj110 witness110 scaled110 6 vertices110 edges110 [32, 307, 576, 592, 832, 848, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code111 adj111 witness111 scaled111 2 vertices111 edges111 [32, 307, 576, 592, 832, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code112 adj112 witness112 scaled112 2 vertices112 edges112 [32, 307, 576, 593, 832, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code113 adj113 witness113 scaled113 2 vertices113 edges113 [32, 308, 576, 592, 832, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code114 adj114 witness114 scaled114 2 vertices114 edges114 [33, 305, 576, 592, 832, 848, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0110To0115
