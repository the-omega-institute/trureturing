/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0095To0100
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

namespace ScoreK6From0095To0100

private def code95 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 2, 0, 1, 0].get⟩

private def adj95 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 5, 9], [2, 4, 6], [5, 8, 9], [2, 8], [6, 7], [4, 6]]

private def witness95 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (5, 2), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (4, 2), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 2)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (2, 2), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled95 : Vector Nat 10 := #v[0, 0, 24, 16, 31, 32, 15, 4, 4, 6]

private def vertices95 : Vector code95.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code95.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code95.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code95.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code95.extra 5))⟩]

private def edges95 : List (code95.Vertex × code95.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code95.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code95.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code95.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code95.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code95.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code95.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code95.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code95.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code96 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 2, 1, 0, 0].get⟩

private def adj96 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 6, 9], [2, 6, 9], [4, 5, 8], [2, 8], [6, 7], [4, 5]]

private def witness96 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (2, 1), (4, 2), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (1, 1), (3, 2), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (3, 2), (0, 1)]]

private def scaled96 : Vector Nat 10 := #v[0, 0, 20, 16, 30, 24, 25, 4, 8, 9]

private def vertices96 : Vector code96.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code96.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code96.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩]

private def edges96 : List (code96.Vertex × code96.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code96.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code96.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code96.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code96.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code97 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 3, 0, 0, 0].get⟩

private def adj97 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 5, 6], [2, 4, 6], [4, 5, 9], [2, 8], [7, 9], [6, 8]]

private def witness97 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled97 : Vector Nat 10 := #v[0, 0, 26, 16, 28, 25, 17, 7, 5, 10]

private def vertices97 : Vector code97.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code97.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code97.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code97.extra 3))⟩]

private def edges97 : List (code97.Vertex × code97.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code97.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code97.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code97.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code97.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code97.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code97.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code98 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 1, 1, 0, 0, 1].get⟩

private def adj98 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 7, 8], [1, 4], [3, 5, 6], [4, 7, 9], [4, 8, 9], [2, 5], [2, 6], [5, 6]]

private def witness98 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 2)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 2)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 3), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (0, 1), (3, 3), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 3), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(4, 2), (4, 2), (3, 2), (3, 2), (2, 2), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled98 : Vector Nat 10 := #v[0, 0, 58, 48, 91, 61, 61, 38, 38, 7]

private def vertices98 : Vector code98.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code98.extra 3))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code98.extra 6))⟩]

private def edges98 : List (code98.Vertex × code98.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code98.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code98.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code98.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code98.extra 6))⟩, Sum.inl 5)]

private def code99 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 1, 1, 0, 1, 0].get⟩

private def adj99 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 7, 8], [1, 4], [3, 5, 9], [4, 6, 7], [5, 8, 9], [2, 5], [2, 6], [4, 6]]

private def witness99 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (3, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 2)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (2, 2), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled99 : Vector Nat 10 := #v[0, 0, 18, 16, 30, 28, 16, 16, 8, 6]

private def vertices99 : Vector code99.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code99.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code99.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code99.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code99.extra 5))⟩]

private def edges99 : List (code99.Vertex × code99.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code99.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code99.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code99.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code99.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code99.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code99.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code99.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code99.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 305, 576, 594, 832, 849, 1104],
  [32, 305, 576, 594, 833, 848, 1104],
  [32, 305, 576, 595, 832, 848, 1104],
  [32, 305, 577, 593, 832, 848, 1105],
  [32, 305, 577, 593, 832, 849, 1104]
]

macro "mostafaReplayScoreK6From0095To0100" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code95 adj95 witness95 scaled95 2 vertices95 edges95 [32, 305, 576, 594, 832, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code96 adj96 witness96 scaled96 2 vertices96 edges96 [32, 305, 576, 594, 833, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code97 adj97 witness97 scaled97 2 vertices97 edges97 [32, 305, 576, 595, 832, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code98 adj98 witness98 scaled98 6 vertices98 edges98 [32, 305, 577, 593, 832, 848, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code99 adj99 witness99 scaled99 2 vertices99 edges99 [32, 305, 577, 593, 832, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0095To0100
