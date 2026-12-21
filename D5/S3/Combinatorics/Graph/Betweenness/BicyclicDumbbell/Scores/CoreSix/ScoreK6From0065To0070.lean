/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0065To0070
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

namespace ScoreK6From0065To0070

private def code65 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 1, 1, 2].get⟩

private def adj65 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 6, 7], [2, 6, 8], [2, 7, 9], [3, 4], [3, 5], [4, 9], [5, 8]]

private def witness65 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled65 : Vector Nat 10 := #v[0, 0, 20, 20, 21, 21, 13, 13, 4, 4]

private def vertices65 : Vector code65.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code65.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code65.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code65.extra 6))⟩]

private def edges65 : List (code65.Vertex × code65.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code65.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code65.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code65.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code65.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code65.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code65.extra 6))⟩, Sum.inl 5)]

private def code66 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 1, 2, 1].get⟩

private def adj66 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 6, 7], [2, 6, 9], [2, 8, 9], [3, 4], [3, 8], [5, 7], [4, 5]]

private def witness66 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (3, 1), (3, 2), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled66 : Vector Nat 10 := #v[0, 0, 19, 22, 22, 16, 18, 10, 12, 3]

private def vertices66 : Vector code66.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code66.extra 6))⟩]

private def edges66 : List (code66.Vertex × code66.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code66.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code66.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code66.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code66.extra 6))⟩, Sum.inl 5)]

private def code67 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 1, 3, 0].get⟩

private def adj67 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 6, 7], [2, 5, 6], [2, 4, 9], [3, 4], [3, 8], [7, 9], [5, 8]]

private def witness67 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled67 : Vector Nat 10 := #v[0, 0, 16, 24, 22, 16, 20, 10, 10, 12]

private def vertices67 : Vector code67.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code67.extra 5))⟩]

private def edges67 : List (code67.Vertex × code67.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code67.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code67.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code67.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code68 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 0, 2, 2, 0].get⟩

private def adj68 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 6, 8], [2, 5, 7], [2, 4, 9], [3, 7], [4, 6], [3, 9], [5, 8]]

private def witness68 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (2, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled68 : Vector Nat 10 := #v[0, 0, 16, 22, 18, 18, 14, 16, 14, 16]

private def vertices68 : Vector code68.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code68.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code68.extra 5))⟩]

private def edges68 : List (code68.Vertex × code68.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inl 5), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code68.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code68.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code68.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code68.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5)]

private def code69 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 3, 4].get, #v[2, 3, 4, 5, 4, 5, 5].get, #v[0, 0, 0, 1, 0, 1, 2].get⟩

private def adj69 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 4, 7], [2, 3, 8], [6, 7, 9], [2, 5], [3, 5], [4, 9], [5, 8]]

private def witness69 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 3), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 3), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (4, 2), (3, 2), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled69 : Vector Nat 10 := #v[0, 0, 65, 65, 78, 48, 26, 26, 20, 14]

private def vertices69 : Vector code69.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code69.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code69.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code69.extra 6))⟩]

private def edges69 : List (code69.Vertex × code69.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inl 5), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code69.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code69.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code69.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code69.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code69.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code69.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 304, 576, 592, 833, 849, 1106],
  [32, 304, 576, 592, 833, 850, 1105],
  [32, 304, 576, 592, 833, 851, 1104],
  [32, 304, 576, 592, 834, 850, 1104],
  [32, 304, 576, 593, 832, 849, 1106]
]

macro "mostafaReplayScoreK6From0065To0070" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code65 adj65 witness65 scaled65 2 vertices65 edges65 [32, 304, 576, 592, 833, 849, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code66 adj66 witness66 scaled66 2 vertices66 edges66 [32, 304, 576, 592, 833, 850, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code67 adj67 witness67 scaled67 2 vertices67 edges67 [32, 304, 576, 592, 833, 851, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code68 adj68 witness68 scaled68 2 vertices68 edges68 [32, 304, 576, 592, 834, 850, 1104]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code69 adj69 witness69 scaled69 6 vertices69 edges69 [32, 304, 576, 593, 832, 849, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0065To0070
