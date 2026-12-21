/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0175To0180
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

namespace ScoreK4From0175To0180

private def code175 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 3, 0, 3].get⟩

private def adj175 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 10, 12], [2, 8], [7, 9], [4, 8], [6, 11], [10, 12], [6, 11]]

private def witness175 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (4, 2), (2, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled175 : Vector Nat 13 := #v[0, 44, 124, 80, 142, 98, 110, 26, 22, 32, 20, 2, 20]

private def vertices175 : Vector code175.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code175.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code175.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code175.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code175.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code175.extra 4))⟩]

private def edges175 : List (code175.Vertex × code175.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code175.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code175.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code175.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code175.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code175.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code175.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code175.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code175.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code175.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code175.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code175.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code175.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code175.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code175.extra 4))⟩, Sum.inl 3)]

private def code176 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 2, 2, 0, 3].get⟩

private def adj176 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 9], [2, 7], [4, 10, 12], [4, 5], [2, 9], [4, 8], [6, 11], [10, 12], [6, 11]]

private def witness176 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (4, 1), (7, 2), (5, 1), (4, 1), (5, 1), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (6, 4), (7, 4), (3, 2), (5, 2), (2, 2), (4, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled176 : Vector Nat 13 := #v[0, 44, 116, 80, 136, 58, 110, 62, 58, 62, 20, 2, 20]

private def vertices176 : Vector code176.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code176.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code176.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code176.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code176.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code176.extra 4))⟩]

private def edges176 : List (code176.Vertex × code176.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code176.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code176.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code176.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code176.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code176.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code176.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code176.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code176.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code176.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code176.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code176.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code176.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code176.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code176.extra 4))⟩, Sum.inl 3)]

private def code177 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 0, 4].get⟩

private def adj177 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 9, 12], [2, 3], [2, 8], [4, 7], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness177 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (3, 2), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled177 : Vector Nat 13 := #v[0, 22, 70, 40, 75, 66, 54, 5, 6, 18, 2, 2, 18]

private def vertices177 : Vector code177.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code177.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code177.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code177.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code177.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code177.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code177.extra 4))⟩]

private def edges177 : List (code177.Vertex × code177.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code177.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code177.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code177.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code177.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code177.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code177.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code177.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code177.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code177.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code177.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code177.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code177.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code177.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code177.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code177.extra 4))⟩, Sum.inl 3)]

private def code178 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 1, 3].get⟩

private def adj178 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [9, 10, 12], [2, 3], [2, 8], [4, 7], [4, 5], [5, 11], [10, 12], [5, 11]]

private def witness178 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 2), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (4, 2), (2, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 1), (3, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 2), (2, 2), (6, 2), (6, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled178 : Vector Nat 13 := #v[0, 44, 140, 80, 150, 110, 108, 10, 12, 128, 20, 2, 20]

private def vertices178 : Vector code178.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code178.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code178.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code178.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code178.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code178.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code178.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code178.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code178.extra 4))⟩]

private def edges178 : List (code178.Vertex × code178.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code178.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code178.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code178.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code178.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code178.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code178.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code178.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code178.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code178.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code178.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code178.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code178.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code178.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code178.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code178.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code178.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code178.extra 4))⟩, Sum.inl 3)]

private def code179 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 3, 0, 3].get⟩

private def adj179 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 10, 12], [2, 3], [2, 8], [7, 9], [4, 8], [5, 11], [10, 12], [5, 11]]

private def witness179 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (2, 2), (5, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled179 : Vector Nat 13 := #v[0, 22, 74, 40, 74, 55, 54, 10, 2, 10, 10, 1, 10]

private def vertices179 : Vector code179.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code179.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code179.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code179.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code179.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code179.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code179.extra 4))⟩]

private def edges179 : List (code179.Vertex × code179.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code179.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code179.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code179.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code179.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code179.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code179.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code179.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code179.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code179.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code179.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code179.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code179.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code179.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code179.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code179.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 289, 291, 560, 819],
  [18, 290, 290, 560, 819],
  [19, 288, 290, 560, 820],
  [19, 288, 290, 561, 819],
  [19, 288, 291, 560, 819]
]

macro "mostafaReplayScoreK4From0175To0180" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code175 adj175 witness175 scaled175 4 vertices175 edges175 [18, 289, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code176 adj176 witness176 scaled176 4 vertices176 edges176 [18, 290, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code177 adj177 witness177 scaled177 2 vertices177 edges177 [19, 288, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code178 adj178 witness178 scaled178 4 vertices178 edges178 [19, 288, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code179 adj179 witness179 scaled179 2 vertices179 edges179 [19, 288, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0175To0180
