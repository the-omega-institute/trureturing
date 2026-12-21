/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0045To0050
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

namespace ScoreK6From0045To0050

private def code45 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 0, 0, 3].get⟩

private def adj45 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 6], [2, 6, 7], [4, 5, 9], [5, 8], [7, 9], [6, 8]]

private def witness45 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (5, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (3, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled45 : Vector Nat 10 := #v[0, 0, 22, 16, 32, 20, 24, 6, 2, 8]

private def vertices45 : Vector code45.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code45.extra 6))⟩]

private def edges45 : List (code45.Vertex × code45.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code45.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code45.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code45.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code45.extra 6))⟩, Sum.inl 5)]

private def code46 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 0, 1, 2].get⟩

private def adj46 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 6], [2, 7, 8], [4, 7, 9], [5, 6], [5, 9], [6, 8]]

private def witness46 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled46 : Vector Nat 10 := #v[0, 0, 25, 16, 34, 15, 19, 2, 4, 5]

private def vertices46 : Vector code46.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code46.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code46.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code46.extra 6))⟩]

private def edges46 : List (code46.Vertex × code46.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code46.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code46.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code46.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code46.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code46.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code46.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code46.extra 6))⟩, Sum.inl 5)]

private def code47 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 1, 0, 2].get⟩

private def adj47 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 7], [2, 6, 8], [5, 7, 9], [4, 6], [5, 9], [6, 8]]

private def witness47 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (5, 1), (3, 2), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled47 : Vector Nat 10 := #v[0, 0, 28, 16, 32, 20, 15, 12, 3, 2]

private def vertices47 : Vector code47.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code47.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code47.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code47.extra 6))⟩]

private def edges47 : List (code47.Vertex × code47.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code47.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code47.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code47.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code47.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code47.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code47.extra 6))⟩, Sum.inl 5)]

private def code48 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 0, 1, 1, 1].get⟩

private def adj48 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 7], [2, 8, 9], [7, 8, 9], [4, 6], [5, 6], [5, 6]]

private def witness48 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 3), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (5, 2), (5, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 3), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2), (3, 3), (1, 1), (1, 1)], #v[(4, 3), (4, 1), (3, 3), (3, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 3), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled48 : Vector Nat 10 := #v[0, 0, 86, 48, 102, 53, 37, 40, 9, 9]

private def vertices48 : Vector code48.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code48.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code48.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code48.extra 6))⟩]

private def edges48 : List (code48.Vertex × code48.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code48.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code48.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code48.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code48.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code48.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code48.extra 6))⟩, Sum.inl 5)]

private def code49 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 1, 0, 1, 0, 0, 2].get⟩

private def adj49 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 7], [1, 4], [2, 3, 6], [6, 7, 8], [4, 5, 9], [2, 5], [5, 9], [6, 8]]

private def witness49 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2)], #v[(4, 1), (5, 2), (3, 1), (4, 2), (3, 2), (1, 1), (2, 2), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (3, 2), (1, 1), (0, 1)]]

private def scaled49 : Vector Nat 10 := #v[0, 0, 22, 16, 36, 14, 24, 8, 2, 4]

private def vertices49 : Vector code49.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code49.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code49.extra 6))⟩]

private def edges49 : List (code49.Vertex × code49.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code49.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code49.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code49.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code49.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 305, 560, 576, 848, 1104, 1107],
  [32, 305, 560, 576, 848, 1105, 1106],
  [32, 305, 560, 576, 849, 1104, 1106],
  [32, 305, 560, 576, 849, 1105, 1105],
  [32, 305, 560, 577, 848, 1104, 1106]
]

macro "mostafaReplayScoreK6From0045To0050" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code45 adj45 witness45 scaled45 2 vertices45 edges45 [32, 305, 560, 576, 848, 1104, 1107]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code46 adj46 witness46 scaled46 2 vertices46 edges46 [32, 305, 560, 576, 848, 1105, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code47 adj47 witness47 scaled47 2 vertices47 edges47 [32, 305, 560, 576, 849, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code48 adj48 witness48 scaled48 6 vertices48 edges48 [32, 305, 560, 576, 849, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code49 adj49 witness49 scaled49 2 vertices49 edges49 [32, 305, 560, 577, 848, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0045To0050
