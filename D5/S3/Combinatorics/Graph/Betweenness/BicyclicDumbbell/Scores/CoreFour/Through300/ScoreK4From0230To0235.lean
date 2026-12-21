/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0230To0235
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

namespace ScoreK4From0230To0235

private def code230 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 3, 3].get⟩

private def adj230 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [10, 11, 13], [2, 3], [1, 7], [2, 6], [2, 9], [8, 10], [4, 9], [4, 12], [11, 13], [4, 12]]

private def witness230 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (8, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (7, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (4, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (6, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (0, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (1, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (6, 2), (8, 2), (2, 2), (7, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (1, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled230 : Vector Nat 14 := #v[0, 56, 176, 42, 122, 66, 42, 66, 168, 160, 144, 22, 2, 22]

private def vertices230 : Vector code230.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code230.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code230.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code230.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code230.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code230.extra 4))⟩]

private def edges230 : List (code230.Vertex × code230.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code230.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code230.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code230.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code230.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code230.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code230.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code230.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code230.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code230.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code230.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code230.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code230.extra 4))⟩, Sum.inl 3)]

private def code231 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 0, 5].get⟩

private def adj231 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 9, 13], [2, 3], [1, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness231 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (5, 2), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled231 : Vector Nat 14 := #v[0, 30, 90, 34, 84, 44, 10, 20, 30, 28, 12, 4, 12, 28]

private def vertices231 : Vector code231.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code231.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code231.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code231.extra 4))⟩]

private def edges231 : List (code231.Vertex × code231.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code231.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code231.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code231.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code231.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code231.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code231.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code231.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code231.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code231.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code231.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code231.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code231.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code231.extra 4))⟩, Sum.inl 3)]

private def code232 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 1, 4].get⟩

private def adj232 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [9, 10, 13], [2, 3], [1, 7], [6, 8], [2, 7], [2, 4], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness232 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled232 : Vector Nat 14 := #v[0, 15, 45, 17, 37, 22, 5, 10, 15, 40, 10, 1, 1, 10]

private def vertices232 : Vector code232.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code232.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code232.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code232.extra 4))⟩]

private def edges232 : List (code232.Vertex × code232.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code232.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code232.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code232.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code232.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code232.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code232.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code232.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code232.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code232.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code232.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code232.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code232.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code232.extra 4))⟩, Sum.inl 3)]

private def code233 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 2, 3].get⟩

private def adj233 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [10, 11, 13], [2, 3], [1, 7], [6, 8], [2, 7], [2, 10], [4, 9], [4, 12], [11, 13], [4, 12]]

private def witness233 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (6, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 2), (6, 2), (8, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (5, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled233 : Vector Nat 14 := #v[0, 30, 90, 34, 61, 44, 10, 20, 30, 80, 72, 11, 1, 11]

private def vertices233 : Vector code233.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code233.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code233.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code233.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code233.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code233.extra 4))⟩]

private def edges233 : List (code233.Vertex × code233.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code233.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code233.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code233.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code233.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code233.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code233.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code233.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code233.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code233.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code233.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code233.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code233.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code233.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code233.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code233.extra 4))⟩, Sum.inl 3)]

private def code234 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 4, 0, 4].get⟩

private def adj234 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 10, 13], [2, 3], [1, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness234 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled234 : Vector Nat 14 := #v[0, 38, 90, 39, 74, 47, 14, 17, 25, 34, 20, 2, 2, 20]

private def vertices234 : Vector code234.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code234.extra 4))⟩]

private def edges234 : List (code234.Vertex × code234.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code234.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code234.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code234.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code234.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code234.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code234.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code234.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code234.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code234.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code234.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code234.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 290, 290, 563, 819],
  [16, 290, 291, 560, 821],
  [16, 290, 291, 561, 820],
  [16, 290, 291, 562, 819],
  [16, 290, 292, 560, 820]
]

macro "mostafaReplayScoreK4From0230To0235" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code230 adj230 witness230 scaled230 4 vertices230 edges230 [16, 290, 290, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code231 adj231 witness231 scaled231 2 vertices231 edges231 [16, 290, 291, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code232 adj232 witness232 scaled232 1 vertices232 edges232 [16, 290, 291, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code233 adj233 witness233 scaled233 2 vertices233 edges233 [16, 290, 291, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code234 adj234 witness234 scaled234 2 vertices234 edges234 [16, 290, 292, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0230To0235
