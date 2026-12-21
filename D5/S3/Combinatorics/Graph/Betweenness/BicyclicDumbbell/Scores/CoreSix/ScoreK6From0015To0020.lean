/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0015To0020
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
