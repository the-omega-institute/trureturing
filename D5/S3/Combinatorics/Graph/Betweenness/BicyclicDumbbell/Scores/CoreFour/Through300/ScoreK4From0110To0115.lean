/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0110To0115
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

namespace ScoreK4From0110To0115

private def code110 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 1, 5].get⟩

private def adj110 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 7], [7, 8, 12], [1, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness110 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (7, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled110 : Vector Nat 13 := #v[0, 38, 74, 74, 4, 2, 16, 72, 25, 11, 4, 11, 25]

private def vertices110 : Vector code110.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code110.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code110.extra 4))⟩]

private def edges110 : List (code110.Vertex × code110.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code110.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code110.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code110.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code110.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code110.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inl 3)]

private def code111 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 2, 4].get⟩

private def adj111 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 7], [8, 9, 12], [1, 5], [4, 6], [2, 5], [2, 8], [3, 7], [3, 10], [9, 11], [10, 12], [3, 11]]

private def witness111 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled111 : Vector Nat 13 := #v[0, 19, 37, 33, 2, 1, 8, 36, 35, 9, 1, 1, 9]

private def vertices111 : Vector code111.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code111.extra 4))⟩]

private def edges111 : List (code111.Vertex × code111.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code111.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code111.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code111.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inl 3)]

private def code112 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 3, 3].get⟩

private def adj112 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 7], [9, 10, 12], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [3, 8], [3, 11], [10, 12], [3, 11]]

private def witness112 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (2, 2), (8, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled112 : Vector Nat 13 := #v[0, 38, 74, 55, 4, 2, 16, 72, 70, 64, 10, 1, 10]

private def vertices112 : Vector code112.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩]

private def edges112 : List (code112.Vertex × code112.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code112.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code112.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code112.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code112.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inl 3)]

private def code113 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 0, 5].get⟩

private def adj113 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 8, 12], [1, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness113 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (7, 4), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled113 : Vector Nat 13 := #v[0, 88, 158, 148, 26, 10, 20, 46, 50, 22, 8, 22, 50]

private def vertices113 : Vector code113.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code113.extra 4))⟩]

private def edges113 : List (code113.Vertex × code113.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inl 3)]

private def code114 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 1, 4].get⟩

private def adj114 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 7, 8], [8, 9, 12], [1, 5], [4, 6], [5, 7], [2, 6], [2, 3], [3, 10], [9, 11], [10, 12], [3, 11]]

private def witness114 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled114 : Vector Nat 13 := #v[0, 44, 79, 66, 13, 5, 10, 23, 70, 18, 2, 2, 18]

private def vertices114 : Vector code114.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code114.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code114.extra 4))⟩]

private def edges114 : List (code114.Vertex × code114.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code114.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code114.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 291, 561, 821],
  [16, 288, 291, 562, 820],
  [16, 288, 291, 563, 819],
  [16, 288, 292, 560, 821],
  [16, 288, 292, 561, 820]
]

macro "mostafaReplayScoreK4From0110To0115" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code110 adj110 witness110 scaled110 2 vertices110 edges110 [16, 288, 291, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code111 adj111 witness111 scaled111 1 vertices111 edges111 [16, 288, 291, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code112 adj112 witness112 scaled112 2 vertices112 edges112 [16, 288, 291, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code113 adj113 witness113 scaled113 4 vertices113 edges113 [16, 288, 292, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code114 adj114 witness114 scaled114 2 vertices114 edges114 [16, 288, 292, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0110To0115
