/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreSix/ScoreK6From0035To0040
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

namespace ScoreK6From0035To0040

private def code35 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 2, 0, 2].get⟩

private def adj35 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 6], [2, 5, 8], [4, 7, 9], [3, 7], [5, 6], [4, 9], [5, 8]]

private def witness35 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (5, 3), (3, 2), (4, 3), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled35 : Vector Nat 10 := #v[0, 0, 91, 71, 78, 54, 28, 29, 13, 8]

private def vertices35 : Vector code35.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code35.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code35.extra 6))⟩]

private def edges35 : List (code35.Vertex × code35.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code35.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code35.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code35.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code35.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code35.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code35.extra 6))⟩, Sum.inl 5)]

private def code36 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 0, 2, 1, 1].get⟩

private def adj36 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 6], [2, 8, 9], [7, 8, 9], [3, 7], [5, 6], [4, 5], [4, 5]]

private def witness36 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled36 : Vector Nat 10 := #v[0, 0, 30, 26, 21, 11, 12, 10, 4, 4]

private def vertices36 : Vector code36.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code36.extra 6))⟩]

private def edges36 : List (code36.Vertex × code36.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code36.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code36.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code36.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code36.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code36.extra 6))⟩, Sum.inl 5)]

private def code37 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 1, 1, 0, 2].get⟩

private def adj37 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 6], [1, 2, 7], [5, 6, 8], [4, 7, 9], [2, 4], [3, 5], [4, 9], [5, 8]]

private def witness37 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (3, 1), (2, 1), (5, 3), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (1, 1), (4, 3), (3, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (5, 3), (3, 1), (4, 3), (1, 1), (2, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 3), (4, 1), (4, 3), (3, 1), (2, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled37 : Vector Nat 10 := #v[0, 0, 73, 73, 61, 61, 48, 48, 10, 10]

private def vertices37 : Vector code37.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code37.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code37.extra 6))⟩]

private def edges37 : List (code37.Vertex × code37.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code37.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code37.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code37.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code37.extra 6))⟩, Sum.inl 5)]

private def code38 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 0, 1, 1, 1, 1].get⟩

private def adj38 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 6], [1, 2, 7], [6, 8, 9], [7, 8, 9], [2, 4], [3, 5], [4, 5], [4, 5]]

private def witness38 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1), (3, 2), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled38 : Vector Nat 10 := #v[0, 0, 26, 26, 15, 15, 16, 16, 3, 3]

private def vertices38 : Vector code38.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code38.extra 5))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code38.extra 6))⟩]

private def edges38 : List (code38.Vertex × code38.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code38.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code38.extra 5))⟩, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code38.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code38.extra 6))⟩, Sum.inl 5)]

private def code39 : Code 6 7 := ⟨#v[0, 1, 2, 2, 3, 4, 4].get, #v[2, 3, 3, 4, 5, 5, 5].get, #v[0, 0, 1, 0, 0, 0, 3].get⟩

private def adj39 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5, 6], [2, 5, 7], [3, 4, 9], [2, 3], [4, 8], [7, 9], [5, 8]]

private def witness39 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled39 : Vector Nat 10 := #v[0, 0, 21, 21, 25, 25, 8, 7, 2, 7]

private def vertices39 : Vector code39.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code39.extra 6))⟩]

private def edges39 : List (code39.Vertex × code39.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 5), (Sum.inl 4, Sum.inl 5), (Sum.inl 4, Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code39.extra 6))⟩), (Sum.inr ⟨6, (⟨0, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code39.extra 6))⟩), (Sum.inr ⟨6, (⟨1, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code39.extra 6))⟩), (Sum.inr ⟨6, (⟨2, by decide⟩ : Fin (code39.extra 6))⟩, Sum.inl 5)]

def keys : List (List Nat) := [
  [32, 304, 560, 576, 850, 1104, 1106],
  [32, 304, 560, 576, 850, 1105, 1105],
  [32, 304, 560, 577, 849, 1104, 1106],
  [32, 304, 560, 577, 849, 1105, 1105],
  [32, 304, 561, 576, 848, 1104, 1107]
]

macro "mostafaReplayScoreK6From0035To0040" : term =>
  `(show MostafaFinal.ScoresOn 6 keys from
      MostafaFourCore.scoresOn_cons_of_compact code35 adj35 witness35 scaled35 6 vertices35 edges35 [32, 304, 560, 576, 850, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code36 adj36 witness36 scaled36 2 vertices36 edges36 [32, 304, 560, 576, 850, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code37 adj37 witness37 scaled37 6 vertices37 edges37 [32, 304, 560, 577, 849, 1104, 1106]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code38 adj38 witness38 scaled38 2 vertices38 edges38 [32, 304, 560, 577, 849, 1105, 1105]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code39 adj39 witness39 scaled39 2 vertices39 edges39 [32, 304, 561, 576, 848, 1104, 1107]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 6))

end ScoreK6From0035To0040
