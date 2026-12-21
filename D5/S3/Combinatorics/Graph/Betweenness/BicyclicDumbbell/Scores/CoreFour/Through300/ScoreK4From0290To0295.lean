/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0290To0295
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

namespace ScoreK4From0290To0295

private def code290 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 3, 3].get⟩

private def adj290 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [10, 11, 13], [2, 4], [4, 9], [8, 10], [6, 9], [6, 12], [11, 13], [6, 12]]

private def witness290 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (9, 2), (4, 1), (6, 2), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (8, 2), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (8, 4), (9, 4), (6, 2), (7, 2), (2, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled290 : Vector Nat 14 := #v[0, 48, 122, 88, 170, 64, 122, 64, 168, 160, 144, 22, 2, 22]

private def vertices290 : Vector code290.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code290.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code290.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code290.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code290.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code290.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code290.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code290.extra 4))⟩]

private def edges290 : List (code290.Vertex × code290.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code290.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code290.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code290.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code290.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code290.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code290.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code290.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code290.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code290.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code290.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code290.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code290.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code290.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code290.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code290.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code290.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code290.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code290.extra 4))⟩, Sum.inl 3)]

private def code291 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 0, 5].get⟩

private def adj291 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 9, 13], [2, 8], [4, 7], [6, 10], [9, 11], [10, 12], [11, 13], [6, 12]]

private def witness291 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 2), (5, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled291 : Vector Nat 14 := #v[0, 24, 62, 44, 86, 56, 84, 8, 14, 28, 12, 4, 12, 28]

private def vertices291 : Vector code291.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code291.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code291.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code291.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code291.extra 4))⟩]

private def edges291 : List (code291.Vertex × code291.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code291.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code291.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code291.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code291.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code291.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code291.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code291.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code291.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code291.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code291.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code291.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code291.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code291.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code291.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code291.extra 4))⟩, Sum.inl 3)]

private def code292 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 1, 4].get⟩

private def adj292 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [9, 10, 13], [2, 8], [4, 7], [4, 6], [6, 11], [10, 12], [11, 13], [6, 12]]

private def witness292 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled292 : Vector Nat 14 := #v[0, 12, 31, 22, 43, 28, 37, 4, 7, 40, 10, 1, 1, 10]

private def vertices292 : Vector code292.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code292.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code292.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code292.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code292.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code292.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code292.extra 4))⟩]

private def edges292 : List (code292.Vertex × code292.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code292.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code292.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code292.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code292.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code292.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code292.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code292.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code292.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code292.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code292.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code292.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code292.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code292.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code292.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code292.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code292.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code292.extra 4))⟩, Sum.inl 3)]

private def code293 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 2, 3].get⟩

private def adj293 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [10, 11, 13], [2, 8], [4, 7], [4, 10], [6, 9], [6, 12], [11, 13], [6, 12]]

private def witness293 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (8, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 2), (6, 2), (2, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled293 : Vector Nat 14 := #v[0, 24, 62, 44, 86, 56, 61, 8, 14, 80, 72, 11, 1, 11]

private def vertices293 : Vector code293.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code293.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code293.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code293.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code293.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code293.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code293.extra 4))⟩]

private def edges293 : List (code293.Vertex × code293.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code293.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code293.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code293.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code293.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code293.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code293.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code293.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code293.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code293.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code293.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code293.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code293.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code293.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code293.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code293.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code293.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code293.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code293.extra 4))⟩, Sum.inl 3)]

private def code294 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 3, 0, 4].get⟩

private def adj294 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 10, 13], [2, 8], [7, 9], [4, 8], [6, 11], [10, 12], [11, 13], [6, 12]]

private def witness294 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled294 : Vector Nat 14 := #v[0, 24, 69, 44, 87, 58, 74, 13, 12, 19, 20, 2, 2, 20]

private def vertices294 : Vector code294.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code294.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code294.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code294.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code294.extra 4))⟩]

private def edges294 : List (code294.Vertex × code294.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code294.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code294.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code294.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code294.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code294.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code294.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code294.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code294.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code294.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code294.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code294.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code294.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code294.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code294.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code294.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 289, 289, 563, 819],
  [18, 289, 290, 560, 821],
  [18, 289, 290, 561, 820],
  [18, 289, 290, 562, 819],
  [18, 289, 291, 560, 820]
]

macro "mostafaReplayScoreK4From0290To0295" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code290 adj290 witness290 scaled290 4 vertices290 edges290 [18, 289, 289, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code291 adj291 witness291 scaled291 2 vertices291 edges291 [18, 289, 290, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code292 adj292 witness292 scaled292 1 vertices292 edges292 [18, 289, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code293 adj293 witness293 scaled293 2 vertices293 edges293 [18, 289, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code294 adj294 witness294 scaled294 2 vertices294 edges294 [18, 289, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0290To0295
