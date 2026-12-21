/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0160To0165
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

namespace ScoreK4From0160To0165

private def code160 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 4, 0, 3].get⟩

private def adj160 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 10, 12], [2, 7], [6, 8], [7, 9], [3, 8], [5, 11], [10, 12], [5, 11]]

private def witness160 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled160 : Vector Nat 13 := #v[0, 22, 54, 74, 46, 55, 14, 10, 14, 22, 10, 1, 10]

private def vertices160 : Vector code160.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code160.extra 4))⟩]

private def edges160 : List (code160.Vertex × code160.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code160.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code160.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code160.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code160.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code160.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code160.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code160.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inl 3)]

private def code161 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 0, 4].get⟩

private def adj161 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 8], [2, 6], [3, 9, 12], [3, 4], [2, 8], [3, 7], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness161 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled161 : Vector Nat 13 := #v[0, 22, 44, 74, 25, 66, 31, 25, 31, 18, 2, 2, 18]

private def vertices161 : Vector code161.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code161.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code161.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code161.extra 4))⟩]

private def edges161 : List (code161.Vertex × code161.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code161.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code161.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code161.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code161.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code161.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code161.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code161.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code161.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inl 3)]

private def code162 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 1, 3].get⟩

private def adj162 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [6, 8, 9], [2, 6], [9, 10, 12], [3, 4], [2, 8], [3, 7], [3, 5], [5, 11], [10, 12], [5, 11]]

private def witness162 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (7, 4), (4, 2), (6, 2), (2, 2), (5, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled162 : Vector Nat 13 := #v[0, 44, 88, 148, 50, 110, 62, 50, 62, 128, 20, 2, 20]

private def vertices162 : Vector code162.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code162.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code162.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code162.extra 4))⟩]

private def edges162 : List (code162.Vertex × code162.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code162.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code162.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code162.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code162.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code162.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code162.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code162.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inl 3)]

private def code163 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 3, 0, 3].get⟩

private def adj163 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 10, 12], [3, 4], [2, 8], [7, 9], [3, 8], [5, 11], [10, 12], [5, 11]]

private def witness163 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled163 : Vector Nat 13 := #v[0, 22, 46, 70, 38, 55, 42, 14, 18, 22, 10, 1, 10]

private def vertices163 : Vector code163.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code163.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code163.extra 4))⟩]

private def edges163 : List (code163.Vertex × code163.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code163.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code163.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code163.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code163.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code163.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code163.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code163.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code163.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inl 3)]

private def code164 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 0, 5].get⟩

private def adj164 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 8, 12], [2, 7], [4, 6], [5, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness164 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (3, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled164 : Vector Nat 13 := #v[0, 44, 122, 80, 152, 148, 8, 14, 50, 22, 8, 22, 50]

private def vertices164 : Vector code164.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code164.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code164.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code164.extra 4))⟩]

private def edges164 : List (code164.Vertex × code164.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code164.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code164.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code164.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code164.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code164.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 289, 292, 560, 819],
  [17, 290, 290, 560, 820],
  [17, 290, 290, 561, 819],
  [17, 290, 291, 560, 819],
  [18, 288, 290, 560, 821]
]

macro "mostafaReplayScoreK4From0160To0165" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code160 adj160 witness160 scaled160 2 vertices160 edges160 [17, 289, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code161 adj161 witness161 scaled161 2 vertices161 edges161 [17, 290, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code162 adj162 witness162 scaled162 4 vertices162 edges162 [17, 290, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code163 adj163 witness163 scaled163 2 vertices163 edges163 [17, 290, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code164 adj164 witness164 scaled164 4 vertices164 edges164 [18, 288, 290, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0160To0165
