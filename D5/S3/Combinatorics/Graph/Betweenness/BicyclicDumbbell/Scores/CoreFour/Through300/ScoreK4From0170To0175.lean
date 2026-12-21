/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0170To0175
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

namespace ScoreK4From0170To0175

private def code170 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 0, 5].get⟩

private def adj170 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 7], [2, 4], [4, 8, 12], [2, 4], [6, 9], [8, 10], [9, 11], [10, 12], [6, 11]]

private def witness170 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 2), (4, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (6, 4), (7, 4), (4, 2), (5, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled170 : Vector Nat 13 := #v[0, 44, 110, 80, 146, 56, 148, 56, 50, 22, 8, 22, 50]

private def vertices170 : Vector code170.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code170.extra 4))⟩]

private def edges170 : List (code170.Vertex × code170.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code170.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inl 3)]

private def code171 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 1, 4].get⟩

private def adj171 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [8, 9, 12], [2, 4], [4, 6], [6, 10], [9, 11], [10, 12], [6, 11]]

private def witness171 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (7, 2), (4, 1), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled171 : Vector Nat 13 := #v[0, 22, 55, 40, 73, 28, 66, 28, 70, 18, 2, 2, 18]

private def vertices171 : Vector code171.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code171.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code171.extra 4))⟩]

private def edges171 : List (code171.Vertex × code171.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code171.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code171.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code171.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code171.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code171.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code171.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code171.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inl 3)]

private def code172 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 2, 3].get⟩

private def adj172 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [9, 10, 12], [2, 4], [4, 9], [6, 8], [6, 11], [10, 12], [6, 11]]

private def witness172 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (8, 2), (4, 1), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (7, 4), (8, 4), (5, 2), (6, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled172 : Vector Nat 13 := #v[0, 44, 110, 80, 146, 56, 110, 56, 140, 128, 20, 2, 20]

private def vertices172 : Vector code172.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code172.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code172.extra 4))⟩]

private def edges172 : List (code172.Vertex × code172.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code172.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code172.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code172.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code172.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code172.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inl 3)]

private def code173 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 0, 4].get⟩

private def adj173 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 9, 12], [2, 8], [4, 7], [6, 10], [9, 11], [10, 12], [6, 11]]

private def witness173 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled173 : Vector Nat 13 := #v[0, 11, 28, 20, 36, 24, 33, 4, 6, 9, 1, 1, 9]

private def vertices173 : Vector code173.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code173.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code173.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code173.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code173.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code173.extra 4))⟩]

private def edges173 : List (code173.Vertex × code173.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code173.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code173.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code173.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code173.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code173.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code173.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code173.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code173.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code173.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code173.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code173.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code173.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inl 3)]

private def code174 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 1, 3].get⟩

private def adj174 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [9, 10, 12], [2, 8], [4, 7], [4, 6], [6, 11], [10, 12], [6, 11]]

private def witness174 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 2), (5, 2), (2, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled174 : Vector Nat 13 := #v[0, 22, 56, 40, 72, 48, 55, 8, 12, 64, 10, 1, 10]

private def vertices174 : Vector code174.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code174.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code174.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code174.extra 4))⟩]

private def edges174 : List (code174.Vertex × code174.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code174.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code174.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code174.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code174.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code174.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code174.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code174.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code174.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 289, 289, 560, 821],
  [18, 289, 289, 561, 820],
  [18, 289, 289, 562, 819],
  [18, 289, 290, 560, 820],
  [18, 289, 290, 561, 819]
]

macro "mostafaReplayScoreK4From0170To0175" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code170 adj170 witness170 scaled170 4 vertices170 edges170 [18, 289, 289, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code171 adj171 witness171 scaled171 2 vertices171 edges171 [18, 289, 289, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code172 adj172 witness172 scaled172 4 vertices172 edges172 [18, 289, 289, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code173 adj173 witness173 scaled173 1 vertices173 edges173 [18, 289, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code174 adj174 witness174 scaled174 2 vertices174 edges174 [18, 289, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0170To0175
