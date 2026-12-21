/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0155To0160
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

namespace ScoreK4From0155To0160

private def code155 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 0, 5].get⟩

private def adj155 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 8, 12], [2, 7], [3, 6], [5, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness155 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled155 : Vector Nat 13 := #v[0, 22, 42, 74, 42, 74, 6, 14, 25, 11, 4, 11, 25]

private def vertices155 : Vector code155.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code155.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code155.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code155.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code155.extra 4))⟩]

private def edges155 : List (code155.Vertex × code155.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code155.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code155.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code155.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code155.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code155.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code155.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inl 3)]

private def code156 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 1, 4].get⟩

private def adj156 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [8, 9, 12], [2, 7], [3, 6], [3, 5], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness156 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled156 : Vector Nat 13 := #v[0, 11, 21, 37, 21, 33, 3, 7, 35, 9, 1, 1, 9]

private def vertices156 : Vector code156.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code156.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code156.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code156.extra 4))⟩]

private def edges156 : List (code156.Vertex × code156.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code156.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code156.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code156.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code156.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code156.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code156.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code156.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code156.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inl 3)]

private def code157 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 2, 3].get⟩

private def adj157 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [9, 10, 12], [2, 7], [3, 6], [3, 9], [5, 8], [5, 11], [10, 12], [5, 11]]

private def witness157 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled157 : Vector Nat 13 := #v[0, 22, 42, 74, 42, 55, 6, 14, 70, 64, 10, 1, 10]

private def vertices157 : Vector code157.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code157.extra 4))⟩]

private def edges157 : List (code157.Vertex × code157.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code157.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code157.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code157.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code157.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inl 3)]

private def code158 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 0, 4].get⟩

private def adj158 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 9, 12], [2, 7], [6, 8], [3, 7], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness158 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled158 : Vector Nat 13 := #v[0, 22, 49, 76, 45, 66, 10, 11, 19, 18, 2, 2, 18]

private def vertices158 : Vector code158.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code158.extra 4))⟩]

private def edges158 : List (code158.Vertex × code158.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code158.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code158.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code158.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code158.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code158.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code158.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code158.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inl 3)]

private def code159 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 1, 3].get⟩

private def adj159 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [9, 10, 12], [2, 7], [6, 8], [3, 7], [3, 5], [5, 11], [10, 12], [5, 11]]

private def witness159 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled159 : Vector Nat 13 := #v[0, 44, 98, 152, 90, 110, 20, 22, 38, 128, 20, 2, 20]

private def vertices159 : Vector code159.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code159.extra 4))⟩]

private def edges159 : List (code159.Vertex × code159.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code159.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code159.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code159.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code159.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code159.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 289, 290, 560, 821],
  [17, 289, 290, 561, 820],
  [17, 289, 290, 562, 819],
  [17, 289, 291, 560, 820],
  [17, 289, 291, 561, 819]
]

macro "mostafaReplayScoreK4From0155To0160" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code155 adj155 witness155 scaled155 2 vertices155 edges155 [17, 289, 290, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code156 adj156 witness156 scaled156 1 vertices156 edges156 [17, 289, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code157 adj157 witness157 scaled157 2 vertices157 edges157 [17, 289, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code158 adj158 witness158 scaled158 2 vertices158 edges158 [17, 289, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code159 adj159 witness159 scaled159 4 vertices159 edges159 [17, 289, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0155To0160
