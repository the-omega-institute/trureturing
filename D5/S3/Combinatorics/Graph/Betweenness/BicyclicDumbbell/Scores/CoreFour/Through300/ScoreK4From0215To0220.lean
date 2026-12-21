/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0215To0220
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

namespace ScoreK4From0215To0220

private def code215 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 3, 4].get⟩

private def adj215 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [9, 10, 13], [1, 6], [2, 5], [2, 8], [7, 9], [4, 8], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness215 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (2, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (2, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled215 : Vector Nat 14 := #v[0, 13, 41, 18, 37, 2, 9, 42, 42, 40, 10, 1, 1, 10]

private def vertices215 : Vector code215.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code215.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code215.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code215.extra 4))⟩]

private def edges215 : List (code215.Vertex × code215.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code215.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code215.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code215.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code215.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code215.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code215.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code215.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code215.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code215.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code215.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code215.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code215.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code215.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code215.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code215.extra 4))⟩, Sum.inl 3)]

private def code216 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 4, 3].get⟩

private def adj216 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [10, 11, 13], [1, 6], [2, 5], [2, 8], [7, 9], [8, 10], [4, 9], [4, 12], [11, 13], [4, 12]]

private def witness216 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (8, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (7, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (0, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (7, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (6, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (1, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (2, 2), (9, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (1, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled216 : Vector Nat 14 := #v[0, 26, 82, 36, 61, 4, 18, 84, 84, 80, 72, 11, 1, 11]

private def vertices216 : Vector code216.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code216.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code216.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code216.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code216.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code216.extra 4))⟩]

private def edges216 : List (code216.Vertex × code216.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code216.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code216.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code216.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code216.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code216.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code216.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code216.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code216.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code216.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code216.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code216.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code216.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code216.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code216.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code216.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code216.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code216.extra 4))⟩, Sum.inl 3)]

private def code217 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 0, 6].get⟩

private def adj217 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 8, 13], [1, 6], [5, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness217 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled217 : Vector Nat 14 := #v[0, 35, 89, 42, 90, 7, 12, 25, 34, 20, 6, 6, 20, 34]

private def vertices217 : Vector code217.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code217.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code217.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code217.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code217.extra 4))⟩]

private def edges217 : List (code217.Vertex × code217.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code217.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code217.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code217.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code217.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code217.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code217.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code217.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code217.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code217.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code217.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code217.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code217.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code217.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code217.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code217.extra 4))⟩, Sum.inl 3)]

private def code218 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 1, 5].get⟩

private def adj218 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [8, 9, 13], [1, 6], [5, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness218 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (8, 4), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled218 : Vector Nat 14 := #v[0, 70, 178, 84, 168, 14, 24, 50, 168, 56, 24, 8, 24, 56]

private def vertices218 : Vector code218.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code218.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code218.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code218.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code218.extra 4))⟩]

private def edges218 : List (code218.Vertex × code218.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code218.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code218.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code218.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code218.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code218.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code218.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code218.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code218.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code218.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code218.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code218.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code218.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code218.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code218.extra 4))⟩, Sum.inl 3)]

private def code219 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 2, 4].get⟩

private def adj219 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [9, 10, 13], [1, 6], [5, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness219 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (6, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled219 : Vector Nat 14 := #v[0, 35, 89, 42, 74, 7, 12, 25, 84, 80, 20, 2, 2, 20]

private def vertices219 : Vector code219.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code219.extra 4))⟩]

private def edges219 : List (code219.Vertex × code219.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code219.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code219.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code219.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code219.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code219.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code219.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code219.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code219.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code219.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code219.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code219.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 290, 563, 820],
  [16, 289, 290, 564, 819],
  [16, 289, 291, 560, 822],
  [16, 289, 291, 561, 821],
  [16, 289, 291, 562, 820]
]

macro "mostafaReplayScoreK4From0215To0220" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code215 adj215 witness215 scaled215 1 vertices215 edges215 [16, 289, 290, 563, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code216 adj216 witness216 scaled216 2 vertices216 edges216 [16, 289, 290, 564, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code217 adj217 witness217 scaled217 2 vertices217 edges217 [16, 289, 291, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code218 adj218 witness218 scaled218 4 vertices218 edges218 [16, 289, 291, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code219 adj219 witness219 scaled219 2 vertices219 edges219 [16, 289, 291, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0215To0220
