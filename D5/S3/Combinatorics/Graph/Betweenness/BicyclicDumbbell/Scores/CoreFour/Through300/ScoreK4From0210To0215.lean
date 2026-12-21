/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0210To0215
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

namespace ScoreK4From0210To0215

private def code210 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 4, 4].get⟩

private def adj210 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [9, 10, 13], [1, 2], [2, 7], [6, 8], [7, 9], [4, 8], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness210 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (8, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (7, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (0, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (2, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (2, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled210 : Vector Nat 14 := #v[0, 25, 73, 20, 74, 20, 80, 84, 84, 80, 20, 2, 2, 20]

private def vertices210 : Vector code210.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code210.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code210.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code210.extra 4))⟩]

private def edges210 : List (code210.Vertex × code210.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code210.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code210.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code210.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code210.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code210.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code210.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code210.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code210.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code210.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code210.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code210.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code210.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code210.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code210.extra 4))⟩, Sum.inl 3)]

private def code211 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 5, 3].get⟩

private def adj211 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [10, 11, 13], [1, 2], [2, 7], [6, 8], [7, 9], [8, 10], [4, 9], [4, 12], [11, 13], [4, 12]]

private def witness211 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (9, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (8, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (6, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (7, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (0, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (7, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (5, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (1, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (8, 2), (9, 2), (2, 2), (9, 2), (7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (1, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled211 : Vector Nat 14 := #v[0, 50, 146, 40, 122, 40, 160, 168, 168, 160, 144, 22, 2, 22]

private def vertices211 : Vector code211.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code211.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code211.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code211.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code211.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code211.extra 4))⟩]

private def edges211 : List (code211.Vertex × code211.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code211.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code211.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code211.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code211.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code211.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code211.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code211.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code211.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code211.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code211.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code211.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code211.extra 4))⟩, Sum.inl 3)]

private def code212 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 0, 7].get⟩

private def adj212 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 7, 13], [1, 6], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness212 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (7, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled212 : Vector Nat 14 := #v[0, 26, 82, 36, 93, 4, 18, 39, 27, 15, 9, 15, 27, 39]

private def vertices212 : Vector code212.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code212.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code212.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code212.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code212.extra 4))⟩]

private def edges212 : List (code212.Vertex × code212.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code212.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code212.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code212.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code212.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code212.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code212.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code212.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code212.extra 4))⟩, Sum.inl 3)]

private def code213 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 1, 6].get⟩

private def adj213 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [7, 8, 13], [1, 6], [2, 5], [2, 4], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness213 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled213 : Vector Nat 14 := #v[0, 13, 41, 18, 45, 2, 9, 42, 17, 10, 3, 3, 10, 17]

private def vertices213 : Vector code213.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code213.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code213.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code213.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code213.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code213.extra 4))⟩]

private def edges213 : List (code213.Vertex × code213.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code213.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code213.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code213.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code213.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code213.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code213.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code213.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code213.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code213.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code213.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code213.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code213.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code213.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code213.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code213.extra 4))⟩, Sum.inl 3)]

private def code214 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 2, 5].get⟩

private def adj214 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [8, 9, 13], [1, 6], [2, 5], [2, 8], [4, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness214 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 2), (8, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled214 : Vector Nat 14 := #v[0, 26, 82, 36, 84, 4, 18, 84, 84, 28, 12, 4, 12, 28]

private def vertices214 : Vector code214.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code214.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code214.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code214.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code214.extra 4))⟩]

private def edges214 : List (code214.Vertex × code214.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code214.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code214.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code214.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code214.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code214.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code214.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code214.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code214.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code214.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code214.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code214.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code214.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code214.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code214.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code214.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 289, 564, 820],
  [16, 289, 289, 565, 819],
  [16, 289, 290, 560, 823],
  [16, 289, 290, 561, 822],
  [16, 289, 290, 562, 821]
]

macro "mostafaReplayScoreK4From0210To0215" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code210 adj210 witness210 scaled210 2 vertices210 edges210 [16, 289, 289, 564, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code211 adj211 witness211 scaled211 4 vertices211 edges211 [16, 289, 289, 565, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code212 adj212 witness212 scaled212 2 vertices212 edges212 [16, 289, 290, 560, 823]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code213 adj213 witness213 scaled213 1 vertices213 edges213 [16, 289, 290, 561, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code214 adj214 witness214 scaled214 2 vertices214 edges214 [16, 289, 290, 562, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0210To0215
