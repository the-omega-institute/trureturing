/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0165To0170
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

namespace ScoreK4From0165To0170

private def code165 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 1, 4].get⟩

private def adj165 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [8, 9, 12], [2, 7], [4, 6], [4, 5], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness165 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled165 : Vector Nat 13 := #v[0, 22, 61, 40, 76, 66, 4, 7, 70, 18, 2, 2, 18]

private def vertices165 : Vector code165.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code165.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code165.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code165.extra 4))⟩]

private def edges165 : List (code165.Vertex × code165.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code165.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code165.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code165.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code165.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code165.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code165.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code165.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code165.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inl 3)]

private def code166 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 2, 3].get⟩

private def adj166 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [9, 10, 12], [2, 7], [4, 6], [4, 9], [5, 8], [5, 11], [10, 12], [5, 11]]

private def witness166 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (2, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled166 : Vector Nat 13 := #v[0, 44, 122, 80, 152, 110, 8, 14, 140, 128, 20, 2, 20]

private def vertices166 : Vector code166.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code166.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code166.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code166.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code166.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code166.extra 4))⟩]

private def edges166 : List (code166.Vertex × code166.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code166.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code166.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code166.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code166.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code166.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code166.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code166.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code166.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code166.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code166.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code166.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inl 3)]

private def code167 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 0, 4].get⟩

private def adj167 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 9, 12], [2, 7], [6, 8], [4, 7], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness167 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled167 : Vector Nat 13 := #v[0, 11, 33, 20, 39, 33, 4, 1, 6, 9, 1, 1, 9]

private def vertices167 : Vector code167.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code167.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code167.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code167.extra 4))⟩]

private def edges167 : List (code167.Vertex × code167.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code167.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code167.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code167.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code167.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code167.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code167.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code167.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code167.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code167.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code167.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inl 3)]

private def code168 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 1, 3].get⟩

private def adj168 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [9, 10, 12], [2, 7], [6, 8], [4, 7], [4, 5], [5, 11], [10, 12], [5, 11]]

private def witness168 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled168 : Vector Nat 13 := #v[0, 22, 66, 40, 78, 55, 8, 2, 12, 64, 10, 1, 10]

private def vertices168 : Vector code168.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code168.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code168.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code168.extra 4))⟩]

private def edges168 : List (code168.Vertex × code168.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code168.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code168.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code168.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code168.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code168.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code168.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code168.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code168.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code168.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code168.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inl 3)]

private def code169 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 4, 0, 3].get⟩

private def adj169 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 10, 12], [2, 7], [6, 8], [7, 9], [4, 8], [5, 11], [10, 12], [5, 11]]

private def witness169 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled169 : Vector Nat 13 := #v[0, 44, 140, 80, 154, 110, 34, 14, 16, 38, 20, 2, 20]

private def vertices169 : Vector code169.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code169.extra 4))⟩]

private def edges169 : List (code169.Vertex × code169.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code169.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code169.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code169.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code169.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code169.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code169.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code169.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code169.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 288, 290, 561, 820],
  [18, 288, 290, 562, 819],
  [18, 288, 291, 560, 820],
  [18, 288, 291, 561, 819],
  [18, 288, 292, 560, 819]
]

macro "mostafaReplayScoreK4From0165To0170" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code165 adj165 witness165 scaled165 2 vertices165 edges165 [18, 288, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code166 adj166 witness166 scaled166 4 vertices166 edges166 [18, 288, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code167 adj167 witness167 scaled167 1 vertices167 edges167 [18, 288, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code168 adj168 witness168 scaled168 2 vertices168 edges168 [18, 288, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code169 adj169 witness169 scaled169 4 vertices169 edges169 [18, 288, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0165To0170
