/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0050To0055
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

namespace ScoreK6From0050To0055

private def code50 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 1, 0, 1, 1].get⟩

private def adj50 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 7], [1, 4], [2, 3, 6], [7, 8, 9], [4, 8, 9], [2, 5], [5, 6], [5, 6]]

private def witness50 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 3), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 3), (2, 1), (4, 3), (3, 3), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (0, 1), (3, 3), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled50 : Vector Nat 10 := #v[0, 0, 74, 48, 110, 31, 63, 30, 11, 11]

private def vertices50 : Vector code50.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code50.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code50.extra 6))⟩]

private def edges50 : List (code50.Vertex × code50.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code50.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code50.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code50.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code50.extra 6))⟩, Sum.inl 5)]

private def code51 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 1, 0, 0, 0, 2].get⟩

private def adj51 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 6, 7], [2, 6, 8], [4, 5, 9], [2, 4], [5, 9], [6, 8]]

private def witness51 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (2, 2), (3, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled51 : Vector Nat 10 := #v[0, 0, 20, 16, 32, 18, 23, 12, 3, 4]

private def vertices51 : Vector code51.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code51.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code51.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code51.extra 6))⟩]

private def edges51 : List (code51.Vertex × code51.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code51.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code51.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code51.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code51.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code51.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code51.extra 6))⟩, Sum.inl 5)]

private def code52 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 1, 0, 0, 1, 1].get⟩

private def adj52 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 6, 7], [2, 8, 9], [4, 8, 9], [2, 4], [5, 6], [5, 6]]

private def witness52 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (5, 3), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (4, 3), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 3), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (5, 3), (1, 1), (4, 3), (3, 3), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1)], #v[(4, 3), (3, 1), (3, 3), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 2), (0, 1)]]

private def scaled52 : Vector Nat 10 := #v[0, 0, 66, 48, 100, 41, 57, 46, 13, 13]

private def vertices52 : Vector code52.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code52.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code52.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code52.extra 6))⟩]

private def edges52 : List (code52.Vertex × code52.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code52.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code52.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code52.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code52.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code52.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code52.extra 6))⟩, Sum.inl 5)]

private def code53 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 2, 0, 0, 0, 0, 2].get⟩

private def adj53 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 5, 7], [3, 4], [2, 7, 8], [4, 6, 9], [6, 9], [7, 8]]

private def witness53 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 1), (4, 3)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 3), (5, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (3, 3)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 3), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 3), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 3), (3, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(3, 1), (6, 3), (2, 1), (5, 3), (3, 3), (4, 3), (1, 1), (2, 2), (0, 1), (1, 1)], #v[(4, 3), (5, 1), (3, 3), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (1, 1), (0, 1)]]

private def scaled53 : Vector Nat 10 := #v[0, 0, 68, 48, 118, 84, 45, 63, 7, 11]

private def vertices53 : Vector code53.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code53.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code53.extra 6))⟩]

private def edges53 : List (code53.Vertex × code53.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code53.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code53.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code53.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code53.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code53.extra 6))⟩, Sum.inl 5)]

private def code54 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 2, 0, 0, 0, 1, 1].get⟩

private def adj54 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 5, 7], [3, 4], [2, 8, 9], [4, 8, 9], [6, 7], [6, 7]]

private def witness54 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 2)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 2), (0, 1)]]

private def scaled54 : Vector Nat 10 := #v[0, 0, 24, 16, 40, 28, 9, 17, 1, 1]

private def vertices54 : Vector code54.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code54.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code54.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code54.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code54.extra 6))⟩]

private def edges54 : List (code54.Vertex × code54.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code54.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code54.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code54.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code54.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code54.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code54.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code54.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code54.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 305, 560, 577, 848, 1105, 1105],
  [32, 305, 561, 576, 848, 1104, 1106],
  [32, 305, 561, 576, 848, 1105, 1105],
  [32, 306, 560, 576, 848, 1104, 1106],
  [32, 306, 560, 576, 848, 1105, 1105]
]

macro "mostafaReplayScoreK6From0050To0055" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code50 adj50 witness50 scaled50 6 vertices50 edges50 [32, 305, 560, 577, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code51 adj51 witness51 scaled51 2 vertices51 edges51 [32, 305, 561, 576, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code52 adj52 witness52 scaled52 6 vertices52 edges52 [32, 305, 561, 576, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code53 adj53 witness53 scaled53 6 vertices53 edges53 [32, 306, 560, 576, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code54 adj54 witness54 scaled54 2 vertices54 edges54 [32, 306, 560, 576, 848, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0050To0055
