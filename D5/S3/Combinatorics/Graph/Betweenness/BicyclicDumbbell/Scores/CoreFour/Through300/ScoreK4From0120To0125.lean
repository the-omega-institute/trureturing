/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0120To0125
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

namespace ScoreK4From0120To0125

private def code120 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 1, 6].get⟩

private def adj120 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [6, 7, 12], [1, 2], [2, 4], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness120 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled120 : Vector Nat 13 := #v[0, 23, 65, 18, 78, 18, 70, 30, 18, 6, 6, 18, 30]

private def vertices120 : Vector code120.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code120.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code120.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code120.extra 4))⟩]

private def edges120 : List (code120.Vertex × code120.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code120.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code120.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code120.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code120.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inl 3)]

private def code121 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 2, 5].get⟩

private def adj121 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [7, 8, 12], [1, 2], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness121 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (6, 2), (7, 2), (3, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled121 : Vector Nat 13 := #v[0, 46, 130, 36, 148, 36, 140, 144, 50, 22, 8, 22, 50]

private def vertices121 : Vector code121.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code121.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code121.extra 4))⟩]

private def edges121 : List (code121.Vertex × code121.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code121.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code121.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code121.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inl 3)]

private def code122 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 3, 4].get⟩

private def adj122 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [8, 9, 12], [1, 2], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness122 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled122 : Vector Nat 13 := #v[0, 23, 65, 18, 66, 18, 70, 72, 70, 18, 2, 2, 18]

private def vertices122 : Vector code122.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code122.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code122.extra 4))⟩]

private def edges122 : List (code122.Vertex × code122.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code122.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code122.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code122.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code122.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inl 3)]

private def code123 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 4, 3].get⟩

private def adj123 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [9, 10, 12], [1, 2], [2, 7], [6, 8], [7, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness123 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (8, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (7, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (0, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (7, 2), (8, 2), (2, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled123 : Vector Nat 13 := #v[0, 46, 130, 36, 110, 36, 140, 144, 140, 128, 20, 2, 20]

private def vertices123 : Vector code123.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code123.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code123.extra 4))⟩]

private def edges123 : List (code123.Vertex × code123.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code123.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code123.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code123.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code123.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code123.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inl 3)]

private def code124 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 0, 6].get⟩

private def adj124 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 7, 12], [1, 6], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness124 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled124 : Vector Nat 13 := #v[0, 12, 36, 16, 39, 2, 8, 15, 9, 3, 3, 9, 15]

private def vertices124 : Vector code124.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code124.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code124.extra 4))⟩]

private def edges124 : List (code124.Vertex × code124.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code124.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code124.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code124.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 289, 561, 822],
  [16, 289, 289, 562, 821],
  [16, 289, 289, 563, 820],
  [16, 289, 289, 564, 819],
  [16, 289, 290, 560, 822]
]

macro "mostafaReplayScoreK4From0120To0125" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code120 adj120 witness120 scaled120 2 vertices120 edges120 [16, 289, 289, 561, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code121 adj121 witness121 scaled121 4 vertices121 edges121 [16, 289, 289, 562, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code122 adj122 witness122 scaled122 2 vertices122 edges122 [16, 289, 289, 563, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code123 adj123 witness123 scaled123 4 vertices123 edges123 [16, 289, 289, 564, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code124 adj124 witness124 scaled124 1 vertices124 edges124 [16, 289, 290, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0120To0125
