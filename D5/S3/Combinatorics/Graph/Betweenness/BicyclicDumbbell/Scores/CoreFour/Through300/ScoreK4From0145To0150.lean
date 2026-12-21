/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0145To0150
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

namespace ScoreK4From0145To0150

private def code145 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 0, 5].get⟩

private def adj145 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 8, 12], [2, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness145 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled145 : Vector Nat 13 := #v[0, 22, 54, 78, 74, 6, 2, 14, 25, 11, 4, 11, 25]

private def vertices145 : Vector code145.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code145.extra 4))⟩]

private def edges145 : List (code145.Vertex × code145.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code145.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code145.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code145.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inl 3)]

private def code146 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 1, 4].get⟩

private def adj146 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [8, 9, 12], [2, 6], [5, 7], [3, 6], [3, 4], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness146 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled146 : Vector Nat 13 := #v[0, 11, 27, 39, 33, 3, 1, 7, 35, 9, 1, 1, 9]

private def vertices146 : Vector code146.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code146.extra 4))⟩]

private def edges146 : List (code146.Vertex × code146.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code146.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code146.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code146.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code146.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code146.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code146.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inl 3)]

private def code147 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 2, 3].get⟩

private def adj147 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [9, 10, 12], [2, 6], [5, 7], [3, 6], [3, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness147 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled147 : Vector Nat 13 := #v[0, 22, 54, 78, 55, 6, 2, 14, 70, 64, 10, 1, 10]

private def vertices147 : Vector code147.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code147.extra 4))⟩]

private def edges147 : List (code147.Vertex × code147.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code147.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code147.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code147.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code147.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code147.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inl 3)]

private def code148 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 0, 4].get⟩

private def adj148 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 9, 12], [2, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness148 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled148 : Vector Nat 13 := #v[0, 22, 59, 80, 66, 15, 6, 9, 21, 18, 2, 2, 18]

private def vertices148 : Vector code148.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code148.extra 4))⟩]

private def edges148 : List (code148.Vertex × code148.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code148.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code148.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code148.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code148.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inl 3)]

private def code149 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 1, 3].get⟩

private def adj149 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [9, 10, 12], [2, 6], [5, 7], [6, 8], [3, 7], [3, 4], [4, 11], [10, 12], [4, 11]]

private def witness149 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled149 : Vector Nat 13 := #v[0, 44, 118, 160, 110, 30, 12, 18, 42, 128, 20, 2, 20]

private def vertices149 : Vector code149.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code149.extra 4))⟩]

private def edges149 : List (code149.Vertex × code149.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code149.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code149.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code149.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 291, 560, 821],
  [17, 288, 291, 561, 820],
  [17, 288, 291, 562, 819],
  [17, 288, 292, 560, 820],
  [17, 288, 292, 561, 819]
]

macro "mostafaReplayScoreK4From0145To0150" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code145 adj145 witness145 scaled145 2 vertices145 edges145 [17, 288, 291, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code146 adj146 witness146 scaled146 1 vertices146 edges146 [17, 288, 291, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code147 adj147 witness147 scaled147 2 vertices147 edges147 [17, 288, 291, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code148 adj148 witness148 scaled148 2 vertices148 edges148 [17, 288, 292, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code149 adj149 witness149 scaled149 4 vertices149 edges149 [17, 288, 292, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0145To0150
