/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0285To0290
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

namespace ScoreK4From0285To0290

private def code285 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 4, 1, 3].get⟩

private def adj285 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 10], [10, 11, 13], [2, 7], [6, 8], [7, 9], [4, 8], [4, 5], [5, 12], [11, 13], [5, 12]]

private def witness285 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled285 : Vector Nat 14 := #v[0, 48, 158, 88, 186, 122, 36, 14, 18, 44, 144, 22, 2, 22]

private def vertices285 : Vector code285.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code285.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code285.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code285.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code285.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code285.extra 4))⟩]

private def edges285 : List (code285.Vertex × code285.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code285.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code285.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code285.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code285.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code285.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code285.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code285.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code285.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code285.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code285.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code285.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code285.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code285.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code285.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code285.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code285.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code285.extra 4))⟩, Sum.inl 3)]

private def code286 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 5, 0, 3].get⟩

private def adj286 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 10], [4, 11, 13], [2, 7], [6, 8], [7, 9], [8, 10], [4, 9], [5, 12], [11, 13], [5, 12]]

private def witness286 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled286 : Vector Nat 14 := #v[0, 24, 82, 44, 90, 61, 26, 12, 6, 14, 28, 11, 1, 11]

private def vertices286 : Vector code286.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code286.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code286.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code286.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code286.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code286.extra 4))⟩]

private def edges286 : List (code286.Vertex × code286.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code286.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code286.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code286.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code286.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code286.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code286.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code286.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code286.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code286.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code286.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code286.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code286.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code286.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code286.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code286.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code286.extra 4))⟩, Sum.inl 3)]

private def code287 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 0, 6].get⟩

private def adj287 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 7], [2, 4], [4, 8, 13], [2, 4], [6, 9], [8, 10], [9, 11], [10, 12], [11, 13], [6, 12]]

private def witness287 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 2), (4, 1), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled287 : Vector Nat 14 := #v[0, 24, 61, 44, 85, 32, 90, 32, 34, 20, 6, 6, 20, 34]

private def vertices287 : Vector code287.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code287.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code287.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code287.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code287.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code287.extra 4))⟩]

private def edges287 : List (code287.Vertex × code287.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code287.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code287.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code287.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code287.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code287.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code287.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code287.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code287.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code287.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code287.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code287.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code287.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code287.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code287.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code287.extra 4))⟩, Sum.inl 3)]

private def code288 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 1, 5].get⟩

private def adj288 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [8, 9, 13], [2, 4], [4, 6], [6, 10], [9, 11], [10, 12], [11, 13], [6, 12]]

private def witness288 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (7, 2), (4, 1), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 4), (9, 4), (7, 4), (8, 4), (5, 2), (6, 2), (3, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled288 : Vector Nat 14 := #v[0, 48, 122, 88, 170, 64, 168, 64, 168, 56, 24, 8, 24, 56]

private def vertices288 : Vector code288.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code288.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code288.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code288.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code288.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code288.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code288.extra 4))⟩]

private def edges288 : List (code288.Vertex × code288.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code288.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code288.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code288.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code288.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code288.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code288.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code288.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code288.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code288.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code288.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code288.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code288.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code288.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code288.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code288.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code288.extra 4))⟩, Sum.inl 3)]

private def code289 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 2, 4].get⟩

private def adj289 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [9, 10, 13], [2, 4], [4, 9], [6, 8], [6, 11], [10, 12], [11, 13], [6, 12]]

private def witness289 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (8, 2), (4, 1), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled289 : Vector Nat 14 := #v[0, 24, 61, 44, 85, 32, 74, 32, 84, 80, 20, 2, 2, 20]

private def vertices289 : Vector code289.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code289.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code289.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code289.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code289.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code289.extra 4))⟩]

private def edges289 : List (code289.Vertex × code289.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code289.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code289.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code289.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code289.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code289.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code289.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code289.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code289.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code289.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code289.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code289.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code289.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code289.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code289.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code289.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code289.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 288, 292, 561, 819],
  [18, 288, 293, 560, 819],
  [18, 289, 289, 560, 822],
  [18, 289, 289, 561, 821],
  [18, 289, 289, 562, 820]
]

macro "mostafaReplayScoreK4From0285To0290" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code285 adj285 witness285 scaled285 4 vertices285 edges285 [18, 288, 292, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code286 adj286 witness286 scaled286 2 vertices286 edges286 [18, 288, 293, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code287 adj287 witness287 scaled287 2 vertices287 edges287 [18, 289, 289, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code288 adj288 witness288 scaled288 4 vertices288 edges288 [18, 289, 289, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code289 adj289 witness289 scaled289 2 vertices289 edges289 [18, 289, 289, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0285To0290
