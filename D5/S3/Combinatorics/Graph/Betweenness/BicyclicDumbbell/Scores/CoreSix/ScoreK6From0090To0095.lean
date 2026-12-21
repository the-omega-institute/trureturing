/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0090To0095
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
