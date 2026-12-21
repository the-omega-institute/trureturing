/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0065To0070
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

namespace ScoreK4From0065To0070

private def code65 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 1, 4].get⟩

private def adj65 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [7, 8, 11], [1, 6], [2, 5], [2, 4], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness65 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled65 : Vector Nat 12 := #v[0, 11, 31, 14, 29, 2, 7, 30, 8, 1, 1, 8]

private def vertices65 : Vector code65.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code65.extra 4))⟩]

private def edges65 : List (code65.Vertex × code65.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code65.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code65.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code65.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code65.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code65.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inl 3)]

private def code66 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 2, 3].get⟩

private def adj66 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [8, 9, 11], [1, 6], [2, 5], [2, 8], [4, 7], [4, 10], [9, 11], [4, 10]]

private def witness66 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled66 : Vector Nat 12 := #v[0, 22, 62, 28, 49, 4, 14, 60, 56, 9, 1, 9]

private def vertices66 : Vector code66.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code66.extra 4))⟩]

private def edges66 : List (code66.Vertex × code66.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code66.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code66.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code66.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code66.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code66.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inl 3)]

private def code67 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 0, 4].get⟩

private def adj67 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 8, 11], [1, 6], [5, 7], [2, 6], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness67 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled67 : Vector Nat 12 := #v[0, 29, 65, 32, 58, 7, 10, 19, 16, 2, 2, 16]

private def vertices67 : Vector code67.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code67.extra 4))⟩]

private def edges67 : List (code67.Vertex × code67.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code67.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code67.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code67.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inl 3)]

private def code68 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 1, 3].get⟩

private def adj68 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [8, 9, 11], [1, 6], [5, 7], [2, 6], [2, 4], [4, 10], [9, 11], [4, 10]]

private def witness68 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled68 : Vector Nat 12 := #v[0, 58, 130, 64, 98, 14, 20, 38, 112, 18, 2, 18]

private def vertices68 : Vector code68.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code68.extra 4))⟩]

private def edges68 : List (code68.Vertex × code68.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code68.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inl 3)]

private def code69 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 0, 3].get⟩

private def adj69 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 9, 11], [1, 6], [5, 7], [6, 8], [2, 7], [4, 10], [9, 11], [4, 10]]

private def witness69 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled69 : Vector Nat 12 := #v[0, 34, 64, 34, 49, 10, 8, 14, 22, 9, 1, 9]

private def vertices69 : Vector code69.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code69.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code69.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code69.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code69.extra 4))⟩]

private def edges69 : List (code69.Vertex × code69.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code69.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code69.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code69.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code69.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code69.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code69.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code69.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code69.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 290, 561, 820],
  [16, 289, 290, 562, 819],
  [16, 289, 291, 560, 820],
  [16, 289, 291, 561, 819],
  [16, 289, 292, 560, 819]
]

macro "mostafaReplayScoreK4From0065To0070" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code65 adj65 witness65 scaled65 1 vertices65 edges65 [16, 289, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code66 adj66 witness66 scaled66 2 vertices66 edges66 [16, 289, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code67 adj67 witness67 scaled67 2 vertices67 edges67 [16, 289, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code68 adj68 witness68 scaled68 4 vertices68 edges68 [16, 289, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code69 adj69 witness69 scaled69 2 vertices69 edges69 [16, 289, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0065To0070
