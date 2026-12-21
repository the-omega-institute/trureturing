/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0150To0155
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

namespace ScoreK4From0150To0155

private def code150 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 5, 0, 3].get⟩

private def adj150 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 10, 12], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [4, 11]]

private def witness150 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled150 : Vector Nat 13 := #v[0, 22, 62, 78, 55, 22, 10, 6, 14, 26, 10, 1, 10]

private def vertices150 : Vector code150.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code150.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code150.extra 4))⟩]

private def edges150 : List (code150.Vertex × code150.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code150.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code150.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code150.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code150.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code150.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inl 3)]

private def code151 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 0, 6].get⟩

private def adj151 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 6], [2, 3], [3, 7, 12], [2, 3], [5, 8], [7, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness151 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled151 : Vector Nat 13 := #v[0, 22, 41, 71, 24, 78, 24, 30, 18, 6, 6, 18, 30]

private def vertices151 : Vector code151.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code151.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code151.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code151.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code151.extra 4))⟩]

private def edges151 : List (code151.Vertex × code151.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code151.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code151.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code151.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code151.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code151.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code151.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inl 3)]

private def code152 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 1, 5].get⟩

private def adj152 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [7, 8, 12], [2, 3], [3, 5], [5, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness152 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (7, 4), (5, 2), (6, 2), (3, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled152 : Vector Nat 13 := #v[0, 44, 82, 142, 48, 148, 48, 144, 50, 22, 8, 22, 50]

private def vertices152 : Vector code152.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code152.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code152.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code152.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code152.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code152.extra 4))⟩]

private def edges152 : List (code152.Vertex × code152.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code152.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code152.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code152.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code152.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code152.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code152.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code152.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code152.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inl 3)]

private def code153 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 2, 4].get⟩

private def adj153 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [8, 9, 12], [2, 3], [3, 8], [5, 7], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness153 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled153 : Vector Nat 13 := #v[0, 22, 41, 71, 24, 66, 24, 72, 70, 18, 2, 2, 18]

private def vertices153 : Vector code153.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code153.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code153.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code153.extra 4))⟩]

private def edges153 : List (code153.Vertex × code153.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code153.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code153.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code153.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code153.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code153.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code153.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code153.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code153.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code153.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code153.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code153.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inl 3)]

private def code154 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 3, 3].get⟩

private def adj154 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [9, 10, 12], [2, 3], [3, 8], [7, 9], [5, 8], [5, 11], [10, 12], [5, 11]]

private def witness154 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (8, 2), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (8, 4), (6, 2), (7, 2), (2, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled154 : Vector Nat 13 := #v[0, 44, 82, 142, 48, 110, 48, 144, 140, 128, 20, 2, 20]

private def vertices154 : Vector code154.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code154.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code154.extra 4))⟩]

private def edges154 : List (code154.Vertex × code154.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code154.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code154.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code154.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code154.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code154.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 293, 560, 819],
  [17, 289, 289, 560, 822],
  [17, 289, 289, 561, 821],
  [17, 289, 289, 562, 820],
  [17, 289, 289, 563, 819]
]

macro "mostafaReplayScoreK4From0150To0155" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code150 adj150 witness150 scaled150 2 vertices150 edges150 [17, 288, 293, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code151 adj151 witness151 scaled151 2 vertices151 edges151 [17, 289, 289, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code152 adj152 witness152 scaled152 4 vertices152 edges152 [17, 289, 289, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code153 adj153 witness153 scaled153 2 vertices153 edges153 [17, 289, 289, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code154 adj154 witness154 scaled154 4 vertices154 edges154 [17, 289, 289, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0150To0155
