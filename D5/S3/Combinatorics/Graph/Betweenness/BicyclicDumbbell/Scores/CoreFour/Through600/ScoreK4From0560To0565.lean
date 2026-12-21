/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0560To0565
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for five four-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK4From0560To0565

private def code560 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 3, 4].get⟩

private def adj560 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 9, 12], [2, 4], [3, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness560 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled560 : Vector Nat 13 := #v[0, 22, 88, 55, 66, 70, 10, 1, 10, 18, 2, 2, 18]

private def vertices560 : Vector code560.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code560.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code560.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code560.extra 4))⟩]

private def edges560 : List (code560.Vertex × code560.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code560.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code560.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code560.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code560.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code560.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code560.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code560.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code560.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code560.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code560.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code560.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inl 3)]

private def code561 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 4, 3].get⟩

private def adj561 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 9], [5, 10, 12], [2, 4], [3, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [4, 11]]

private def witness561 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled561 : Vector Nat 13 := #v[0, 22, 90, 66, 55, 64, 18, 2, 2, 18, 10, 1, 10]

private def vertices561 : Vector code561.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code561.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code561.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code561.extra 4))⟩]

private def edges561 : List (code561.Vertex × code561.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code561.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code561.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code561.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code561.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code561.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code561.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code561.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code561.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code561.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code561.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code561.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inl 3)]

private def code562 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 2, 3, 3].get⟩

private def adj562 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 10, 12], [2, 6], [4, 5], [3, 8], [7, 9], [3, 8], [4, 11], [10, 12], [4, 11]]

private def witness562 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled562 : Vector Nat 13 := #v[0, 44, 176, 110, 110, 140, 128, 20, 2, 20, 20, 2, 20]

private def vertices562 : Vector code562.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code562.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code562.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code562.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code562.extra 4))⟩]

private def edges562 : List (code562.Vertex × code562.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code562.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code562.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code562.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code562.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code562.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code562.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code562.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code562.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code562.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code562.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code562.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code562.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inl 3)]

private def code563 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 1, 1, 3, 3].get⟩

private def adj563 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 10, 12], [2, 5], [3, 8], [7, 9], [3, 8], [5, 11], [10, 12], [5, 11]]

private def witness563 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (6, 2), (5, 2), (2, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled563 : Vector Nat 13 := #v[0, 44, 180, 110, 128, 110, 128, 20, 2, 20, 20, 2, 20]

private def vertices563 : Vector code563.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code563.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code563.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code563.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code563.extra 4))⟩]

private def edges563 : List (code563.Vertex × code563.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code563.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code563.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code563.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code563.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code563.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code563.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code563.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code563.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code563.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code563.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code563.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code563.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inl 3)]

private def code564 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 0, 3, 4].get⟩

private def adj564 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 9, 12], [4, 7], [6, 8], [4, 7], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness564 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled564 : Vector Nat 13 := #v[0, 22, 94, 40, 55, 66, 10, 1, 10, 18, 2, 2, 18]

private def vertices564 : Vector code564.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code564.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code564.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code564.extra 4))⟩]

private def edges564 : List (code564.Vertex × code564.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code564.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code564.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code564.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code564.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code564.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code564.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code564.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code564.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code564.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code564.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code564.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 305, 547, 820],
  [17, 288, 305, 548, 819],
  [17, 288, 306, 547, 819],
  [17, 289, 305, 547, 819],
  [18, 288, 304, 547, 820]
]

macro "mostafaReplayScoreK4From0560To0565" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code560 adj560 witness560 scaled560 2 vertices560 edges560 [17, 288, 305, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code561 adj561 witness561 scaled561 2 vertices561 edges561 [17, 288, 305, 548, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code562 adj562 witness562 scaled562 4 vertices562 edges562 [17, 288, 306, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code563 adj563 witness563 scaled563 4 vertices563 edges563 [17, 289, 305, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code564 adj564 witness564 scaled564 2 vertices564 edges564 [18, 288, 304, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0560To0565
