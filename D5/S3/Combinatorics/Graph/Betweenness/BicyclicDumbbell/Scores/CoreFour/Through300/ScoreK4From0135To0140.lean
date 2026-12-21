/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0135To0140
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

namespace ScoreK4From0135To0140

private def code135 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 1, 4].get⟩

private def adj135 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [8, 9, 12], [2, 3], [1, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness135 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled135 : Vector Nat 13 := #v[0, 26, 76, 19, 66, 29, 19, 29, 70, 18, 2, 2, 18]

private def vertices135 : Vector code135.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code135.extra 4))⟩]

private def edges135 : List (code135.Vertex × code135.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code135.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code135.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code135.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code135.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code135.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code135.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inl 3)]

private def code136 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 2, 3].get⟩

private def adj136 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [9, 10, 12], [2, 3], [1, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness136 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (7, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (6, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (0, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (5, 2), (7, 2), (2, 2), (6, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled136 : Vector Nat 13 := #v[0, 52, 152, 38, 110, 58, 38, 58, 140, 128, 20, 2, 20]

private def vertices136 : Vector code136.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code136.extra 4))⟩]

private def edges136 : List (code136.Vertex × code136.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code136.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code136.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code136.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code136.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code136.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inl 3)]

private def code137 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 0, 4].get⟩

private def adj137 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 9, 12], [2, 3], [1, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness137 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled137 : Vector Nat 13 := #v[0, 14, 38, 15, 33, 19, 5, 9, 13, 9, 1, 1, 9]

private def vertices137 : Vector code137.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code137.extra 4))⟩]

private def edges137 : List (code137.Vertex × code137.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code137.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code137.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code137.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code137.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code137.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inl 3)]

private def code138 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 1, 3].get⟩

private def adj138 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [9, 10, 12], [2, 3], [1, 7], [6, 8], [2, 7], [2, 4], [4, 11], [10, 12], [4, 11]]

private def witness138 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (5, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled138 : Vector Nat 13 := #v[0, 28, 76, 30, 55, 38, 10, 18, 26, 64, 10, 1, 10]

private def vertices138 : Vector code138.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code138.extra 4))⟩]

private def edges138 : List (code138.Vertex × code138.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code138.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code138.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code138.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code138.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code138.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code138.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inl 3)]

private def code139 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 4, 0, 3].get⟩

private def adj139 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 10, 12], [2, 3], [1, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [4, 11]]

private def witness139 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (7, 4), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled139 : Vector Nat 13 := #v[0, 70, 148, 68, 110, 80, 28, 32, 44, 58, 20, 2, 20]

private def vertices139 : Vector code139.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code139.extra 4))⟩]

private def edges139 : List (code139.Vertex × code139.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code139.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code139.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code139.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 290, 290, 561, 820],
  [16, 290, 290, 562, 819],
  [16, 290, 291, 560, 820],
  [16, 290, 291, 561, 819],
  [16, 290, 292, 560, 819]
]

macro "mostafaReplayScoreK4From0135To0140" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code135 adj135 witness135 scaled135 2 vertices135 edges135 [16, 290, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code136 adj136 witness136 scaled136 4 vertices136 edges136 [16, 290, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code137 adj137 witness137 scaled137 1 vertices137 edges137 [16, 290, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code138 adj138 witness138 scaled138 2 vertices138 edges138 [16, 290, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code139 adj139 witness139 scaled139 4 vertices139 edges139 [16, 290, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0135To0140
