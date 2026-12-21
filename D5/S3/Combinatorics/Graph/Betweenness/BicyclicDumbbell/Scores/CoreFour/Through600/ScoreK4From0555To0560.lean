/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0555To0560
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

namespace ScoreK4From0555To0560

private def code555 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 3, 3, 3].get⟩

private def adj555 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 10, 12], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [2, 8], [3, 11], [10, 12], [3, 11]]

private def witness555 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 2), (7, 1)], #v[(4, 2), (3, 2), (2, 2), (7, 2), (4, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled555 : Vector Nat 13 := #v[0, 156, 110, 110, 144, 140, 128, 20, 2, 20, 20, 2, 20]

private def vertices555 : Vector code555.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code555.extra 4))⟩]

private def edges555 : List (code555.Vertex × code555.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code555.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code555.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code555.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code555.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code555.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code555.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code555.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code555.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code555.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inl 3)]

private def code556 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 1, 3, 4].get⟩

private def adj556 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 9, 12], [1, 4], [2, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness556 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled556 : Vector Nat 13 := #v[0, 82, 55, 64, 66, 70, 10, 1, 10, 18, 2, 2, 18]

private def vertices556 : Vector code556.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code556.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code556.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code556.extra 4))⟩]

private def edges556 : List (code556.Vertex × code556.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code556.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code556.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code556.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code556.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code556.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code556.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code556.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code556.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code556.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code556.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code556.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inl 3)]

private def code557 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 2, 3, 3].get⟩

private def adj557 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 10, 12], [1, 6], [4, 5], [2, 8], [7, 9], [2, 8], [4, 11], [10, 12], [4, 11]]

private def witness557 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 2), (7, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (7, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (7, 2), (6, 2), (2, 2), (4, 2), (3, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled557 : Vector Nat 13 := #v[0, 164, 110, 128, 110, 140, 128, 20, 2, 20, 20, 2, 20]

private def vertices557 : Vector code557.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code557.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code557.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code557.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code557.extra 4))⟩]

private def edges557 : List (code557.Vertex × code557.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code557.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code557.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code557.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code557.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code557.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code557.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code557.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code557.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code557.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code557.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code557.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code557.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inl 3)]

private def code558 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 3, 5].get⟩

private def adj558 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 8, 12], [3, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness558 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 4), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled558 : Vector Nat 13 := #v[0, 44, 176, 110, 148, 20, 2, 20, 50, 22, 8, 22, 50]

private def vertices558 : Vector code558.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code558.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code558.extra 4))⟩]

private def edges558 : List (code558.Vertex × code558.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code558.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code558.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code558.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code558.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code558.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inl 3)]

private def code559 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 4, 4].get⟩

private def adj559 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 9, 12], [3, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness559 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled559 : Vector Nat 13 := #v[0, 11, 45, 33, 33, 9, 1, 1, 9, 9, 1, 1, 9]

private def vertices559 : Vector code559.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code559.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code559.extra 4))⟩]

private def edges559 : List (code559.Vertex × code559.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code559.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code559.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code559.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code559.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code559.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code559.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code559.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code559.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code559.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code559.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 307, 547, 819],
  [16, 289, 305, 547, 820],
  [16, 289, 306, 547, 819],
  [17, 288, 304, 547, 821],
  [17, 288, 304, 548, 820]
]

macro "mostafaReplayScoreK4From0555To0560" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code555 adj555 witness555 scaled555 4 vertices555 edges555 [16, 288, 307, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code556 adj556 witness556 scaled556 2 vertices556 edges556 [16, 289, 305, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code557 adj557 witness557 scaled557 4 vertices557 edges557 [16, 289, 306, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code558 adj558 witness558 scaled558 4 vertices558 edges558 [17, 288, 304, 547, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code559 adj559 witness559 scaled559 1 vertices559 edges559 [17, 288, 304, 548, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0555To0560
