/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0115To0120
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

namespace ScoreK6From0115To0120

private def code115 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 1, 0, 0, 0, 1, 1].get⟩

private def adj115 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 7], [2, 5], [4, 6, 8], [3, 5, 9], [3, 8, 9], [5, 7], [6, 7]]

private def witness115 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 2), (3, 2), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled115 : Vector Nat 10 := #v[0, 16, 0, 29, 16, 30, 27, 11, 6, 1]

private def vertices115 : Vector code115.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code115.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code115.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code115.extra 6))⟩]

private def edges115 : List (code115.Vertex × code115.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code115.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code115.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code115.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code115.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code115.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code115.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code115.extra 6))⟩, Sum.inl 5)]

private def code116 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 1, 0, 0, 0, 2, 0].get⟩

private def adj116 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 7], [2, 5], [4, 6, 8], [3, 5, 7], [3, 6, 9], [5, 9], [7, 8]]

private def witness116 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1)]]

private def scaled116 : Vector Nat 10 := #v[0, 16, 0, 28, 16, 33, 27, 11, 6, 5]

private def vertices116 : Vector code116.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code116.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code116.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code116.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code116.extra 5))⟩]

private def edges116 : List (code116.Vertex × code116.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code116.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code116.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code116.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code116.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code116.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code116.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code116.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code116.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code117 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 1, 0, 0, 1, 1, 0].get⟩

private def adj117 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 7], [2, 5], [4, 8, 9], [3, 7, 8], [3, 6, 9], [5, 6], [5, 7]]

private def witness117 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (7, 2), (2, 1), (6, 2), (5, 2), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (0, 1), (5, 2), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (5, 2), (0, 1), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled117 : Vector Nat 10 := #v[0, 16, 0, 28, 16, 30, 17, 17, 15, 15]

private def vertices117 : Vector code117.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code117.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code117.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code117.extra 5))⟩]

private def edges117 : List (code117.Vertex × code117.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code117.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code117.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code117.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code117.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code117.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code117.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code117.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code118 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 1, 0, 1, 0, 1, 0].get⟩

private def adj118 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 8], [2, 5], [4, 6, 9], [3, 5, 7], [6, 8, 9], [3, 7], [5, 7]]

private def witness118 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (5, 3)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (4, 3)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 3), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 3), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (3, 3), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (2, 2)], #v[(4, 2), (3, 2), (4, 2), (2, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (5, 3), (1, 1), (4, 3), (3, 3), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(5, 3), (4, 3), (3, 1), (3, 3), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (0, 1)]]

private def scaled118 : Vector Nat 10 := #v[0, 48, 0, 93, 48, 93, 96, 36, 15, 15]

private def vertices118 : Vector code118.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code118.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code118.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code118.extra 5))⟩]

private def edges118 : List (code118.Vertex × code118.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code118.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code118.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code118.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code118.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code118.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code118.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code118.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code119 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[1, 1, 0, 1, 1, 0, 0].get⟩

private def adj119 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 8], [2, 5], [4, 7, 9], [3, 7, 9], [5, 6, 8], [3, 7], [5, 6]]

private def witness119 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (7, 3), (2, 1), (6, 3), (5, 3), (3, 1), (4, 2), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (6, 3), (1, 1), (5, 3), (4, 3), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(7, 3), (6, 3), (0, 1), (5, 3), (1, 1), (2, 1), (4, 2), (3, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (5, 3), (0, 1), (4, 3), (3, 3), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(6, 3), (5, 3), (1, 1), (4, 3), (0, 1), (1, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(5, 3), (4, 3), (2, 1), (3, 3), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 2), (3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 3)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 3), (0, 1)]]

private def scaled119 : Vector Nat 10 := #v[0, 48, 0, 89, 48, 89, 70, 70, 27, 27]

private def vertices119 : Vector code119.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code119.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code119.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code119.extra 4))⟩]

private def edges119 : List (code119.Vertex × code119.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code119.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code119.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code119.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code119.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code119.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

def keys : List (List Nat) := [
  [33, 305, 576, 592, 832, 849, 1105],
  [33, 305, 576, 592, 832, 850, 1104],
  [33, 305, 576, 592, 833, 849, 1104],
  [33, 305, 576, 593, 832, 849, 1104],
  [33, 305, 576, 593, 833, 848, 1104]
]

macro "mostafaReplayScoreK6From0115To0120" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code115 adj115 witness115 scaled115 2 vertices115 edges115 [33, 305, 576, 592, 832, 849, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code116 adj116 witness116 scaled116 2 vertices116 edges116 [33, 305, 576, 592, 832, 850, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code117 adj117 witness117 scaled117 2 vertices117 edges117 [33, 305, 576, 592, 833, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code118 adj118 witness118 scaled118 6 vertices118 edges118 [33, 305, 576, 593, 832, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code119 adj119 witness119 scaled119 6 vertices119 edges119 [33, 305, 576, 593, 833, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0115To0120
