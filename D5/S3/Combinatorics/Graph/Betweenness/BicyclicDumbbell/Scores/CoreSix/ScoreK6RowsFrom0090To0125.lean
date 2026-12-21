/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6RowsFrom0090To0125
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/MostafaOrbitScoresK6
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for 35 six-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK6From0090To0095

private def code90 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 1, 0, 2, 0].get⟩

private def adj90 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 5, 8], [2, 4, 6], [5, 7, 9], [2, 6], [4, 9], [6, 8]]

private def witness90 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (4, 1), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled90 : Vector Nat 10 := #v[0, 0, 20, 16, 34, 32, 14, 4, 6, 4]

private def vertices90 : Vector code90.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code90.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code90.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code90.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code90.extra 5))⟩]

private def edges90 : List (code90.Vertex × code90.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code90.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code90.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code90.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code90.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code90.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code90.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code90.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code90.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code91 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 1, 1, 0, 1].get⟩

private def adj91 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 6, 8], [2, 8, 9], [4, 7, 9], [2, 6], [4, 5], [5, 6]]

private def witness91 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled91 : Vector Nat 10 := #v[0, 0, 19, 16, 31, 17, 21, 10, 12, 2]

private def vertices91 : Vector code91.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code91.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code91.extra 6))⟩]

private def edges91 : List (code91.Vertex × code91.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code91.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code91.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code91.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code91.extra 6))⟩, Sum.inl 5)]

private def code92 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 1, 1, 1, 0].get⟩

private def adj92 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 8, 9], [2, 6, 8], [5, 7, 9], [2, 6], [4, 5], [4, 6]]

private def witness92 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (4, 1), (5, 1), (3, 1), (3, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (2, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled92 : Vector Nat 10 := #v[0, 0, 18, 16, 30, 24, 16, 4, 18, 12]

private def vertices92 : Vector code92.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code92.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code92.extra 5))⟩]

private def edges92 : List (code92.Vertex × code92.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code92.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code92.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code92.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code92.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code93 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 1, 2, 0, 0].get⟩

private def adj93 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 6, 8], [2, 6, 9], [4, 5, 7], [2, 6], [4, 9], [5, 8]]

private def witness93 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 1), (3, 2), (2, 1), (4, 1), (3, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (3, 2), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (2, 1), (1, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (3, 2)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1)]]

private def scaled93 : Vector Nat 10 := #v[0, 0, 18, 16, 32, 20, 28, 8, 6, 6]

private def vertices93 : Vector code93.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code93.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code93.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩]

private def edges93 : List (code93.Vertex × code93.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code93.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code93.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code93.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code93.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code94 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 1, 0, 2, 0, 0, 1].get⟩

private def adj94 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 7], [1, 4], [3, 5, 6], [2, 4, 9], [4, 8, 9], [2, 8], [6, 7], [5, 6]]

private def witness94 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (4, 2)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 3), (1, 1)], #v[(4, 3), (3, 1), (3, 3), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 3), (1, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (2, 2), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled94 : Vector Nat 10 := #v[0, 0, 68, 48, 93, 77, 49, 18, 22, 9]

private def vertices94 : Vector code94.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code94.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code94.extra 6))⟩]

private def edges94 : List (code94.Vertex × code94.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code94.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code94.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code94.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code94.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code94.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 305, 576, 593, 832, 850, 1104],
  [32, 305, 576, 593, 833, 848, 1105],
  [32, 305, 576, 593, 833, 849, 1104],
  [32, 305, 576, 593, 834, 848, 1104],
  [32, 305, 576, 594, 832, 848, 1105]
]

macro "mostafaReplayScoreK6From0090To0095" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code90 adj90 witness90 scaled90 2 vertices90 edges90 [32, 305, 576, 593, 832, 850, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code91 adj91 witness91 scaled91 2 vertices91 edges91 [32, 305, 576, 593, 833, 848, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code92 adj92 witness92 scaled92 2 vertices92 edges92 [32, 305, 576, 593, 833, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code93 adj93 witness93 scaled93 2 vertices93 edges93 [32, 305, 576, 593, 834, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code94 adj94 witness94 scaled94 6 vertices94 edges94 [32, 305, 576, 594, 832, 848, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0090To0095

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

namespace ScoreK6From0105To0110

private def code105 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 1, 0, 0, 1].get⟩

private def adj105 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 8], [1, 5], [5, 6, 7], [3, 4], [2, 4, 9], [4, 8, 9], [2, 7], [6, 7]]

private def witness105 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 2)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 2)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled105 : Vector Nat 10 := #v[0, 0, 18, 16, 37, 28, 24, 14, 4, 1]

private def vertices105 : Vector code105.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code105.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code105.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code105.extra 3))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code105.extra 6))⟩]

private def edges105 : List (code105.Vertex × code105.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code105.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code105.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code105.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code105.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code105.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code105.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code105.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code105.extra 6))⟩, Sum.inl 5)]

private def code106 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 1, 0, 1, 0].get⟩

private def adj106 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 8], [1, 5], [5, 6, 9], [3, 4], [2, 4, 7], [6, 8, 9], [2, 7], [4, 7]]

private def witness106 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (4, 3)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (6, 3), (4, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (3, 3)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (5, 3), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (3, 3), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (4, 3), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (2, 2)], #v[(3, 2), (5, 2), (2, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (1, 1)], #v[(2, 1), (6, 3), (1, 1), (5, 3), (3, 3), (4, 3), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(4, 3), (4, 1), (3, 3), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (0, 1)]]

private def scaled106 : Vector Nat 10 := #v[0, 0, 59, 48, 115, 84, 90, 36, 10, 20]

private def vertices106 : Vector code106.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code106.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code106.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code106.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩]

private def edges106 : List (code106.Vertex × code106.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code106.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code106.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code106.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code106.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code106.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code106.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code107 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 1, 1, 0, 0].get⟩

private def adj107 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 8], [1, 5], [5, 7, 9], [3, 4], [2, 7, 9], [4, 6, 8], [2, 7], [4, 6]]

private def witness107 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 3), (1, 1), (6, 3), (4, 3), (5, 3), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(7, 3), (0, 1), (6, 3), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (6, 3), (0, 1), (5, 3), (3, 3), (4, 3), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(6, 3), (1, 1), (5, 3), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (3, 1)], #v[(4, 3), (3, 1), (3, 3), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(5, 3), (2, 1), (4, 3), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (0, 1), (3, 3)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 3), (0, 1)]]

private def scaled107 : Vector Nat 10 := #v[0, 0, 53, 48, 113, 84, 57, 75, 22, 28]

private def vertices107 : Vector code107.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code107.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code107.extra 4))⟩]

private def edges107 : List (code107.Vertex × code107.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code107.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code107.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code107.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code107.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code107.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code108 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 0, 2, 0, 0, 0].get⟩

private def adj108 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 8], [1, 5], [5, 6, 7], [3, 4], [2, 4, 7], [4, 6, 9], [2, 9], [7, 8]]

private def witness108 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (6, 2), (5, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (5, 2), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (3, 2), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (4, 2), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(2, 1), (6, 2), (1, 1), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1)]]

private def scaled108 : Vector Nat 10 := #v[0, 0, 22, 16, 36, 28, 24, 14, 4, 6]

private def vertices108 : Vector code108.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code108.extra 3))⟩]

private def edges108 : List (code108.Vertex × code108.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code108.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code108.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code108.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code109 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 2, 1, 1, 0, 0, 0].get⟩

private def adj109 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 8, 9], [1, 5], [5, 6, 7], [3, 4], [4, 7, 8], [4, 6, 9], [2, 6], [2, 7]]

private def witness109 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (7, 2), (1, 1), (6, 2), (4, 2), (5, 2), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(7, 2), (0, 1), (6, 2), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (6, 2), (0, 1), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(6, 2), (1, 1), (5, 2), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled109 : Vector Nat 10 := #v[0, 0, 18, 16, 36, 28, 18, 18, 12, 12]

private def vertices109 : Vector code109.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code109.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code109.extra 1))⟩, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code109.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code109.extra 3))⟩]

private def edges109 : List (code109.Vertex × code109.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code109.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code109.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code109.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code109.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code109.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code109.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code109.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code109.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 306, 576, 593, 832, 848, 1105],
  [32, 306, 576, 593, 832, 849, 1104],
  [32, 306, 576, 593, 833, 848, 1104],
  [32, 306, 576, 594, 832, 848, 1104],
  [32, 306, 577, 593, 832, 848, 1104]
]

macro "mostafaReplayScoreK6From0105To0110" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code105 adj105 witness105 scaled105 2 vertices105 edges105 [32, 306, 576, 593, 832, 848, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code106 adj106 witness106 scaled106 6 vertices106 edges106 [32, 306, 576, 593, 832, 849, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code107 adj107 witness107 scaled107 6 vertices107 edges107 [32, 306, 576, 593, 833, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code108 adj108 witness108 scaled108 2 vertices108 edges108 [32, 306, 576, 594, 832, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code109 adj109 witness109 scaled109 2 vertices109 edges109 [32, 306, 577, 593, 832, 848, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0105To0110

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
