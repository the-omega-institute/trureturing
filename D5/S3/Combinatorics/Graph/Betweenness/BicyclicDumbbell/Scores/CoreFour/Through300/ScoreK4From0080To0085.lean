/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0080To0085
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

namespace ScoreK4From0080To0085

private def code80 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 0, 4].get⟩

private def adj80 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 8, 11], [2, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness80 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled80 : Vector Nat 12 := #v[0, 10, 24, 33, 29, 3, 1, 6, 8, 1, 1, 8]

private def vertices80 : Vector code80.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code80.extra 4))⟩]

private def edges80 : List (code80.Vertex × code80.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inl 3)]

private def code81 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 1, 3].get⟩

private def adj81 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [8, 9, 11], [2, 6], [5, 7], [3, 6], [3, 4], [4, 10], [9, 11], [4, 10]]

private def witness81 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled81 : Vector Nat 12 := #v[0, 20, 48, 66, 49, 6, 2, 12, 56, 9, 1, 9]

private def vertices81 : Vector code81.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code81.extra 4))⟩]

private def edges81 : List (code81.Vertex × code81.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code81.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code81.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inl 3)]

private def code82 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 0, 3].get⟩

private def adj82 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 9, 11], [2, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [4, 10]]

private def witness82 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled82 : Vector Nat 12 := #v[0, 40, 104, 132, 98, 28, 12, 16, 36, 18, 2, 18]

private def vertices82 : Vector code82.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code82.extra 4))⟩]

private def edges82 : List (code82.Vertex × code82.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code82.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code82.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code82.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inl 3)]

private def code83 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 0, 5].get⟩

private def adj83 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 6], [2, 3], [3, 7, 11], [2, 3], [5, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness83 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 4), (7, 4), (6, 4), (4, 2), (5, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled83 : Vector Nat 12 := #v[0, 40, 74, 122, 42, 128, 42, 44, 20, 8, 20, 44]

private def vertices83 : Vector code83.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code83.extra 4))⟩]

private def edges83 : List (code83.Vertex × code83.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inl 3)]

private def code84 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 1, 4].get⟩

private def adj84 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [7, 8, 11], [2, 3], [3, 5], [5, 9], [8, 10], [9, 11], [5, 10]]

private def witness84 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled84 : Vector Nat 12 := #v[0, 20, 37, 61, 21, 58, 21, 60, 16, 2, 2, 16]

private def vertices84 : Vector code84.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code84.extra 4))⟩]

private def edges84 : List (code84.Vertex × code84.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 291, 560, 820],
  [17, 288, 291, 561, 819],
  [17, 288, 292, 560, 819],
  [17, 289, 289, 560, 821],
  [17, 289, 289, 561, 820]
]

macro "mostafaReplayScoreK4From0080To0085" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code80 adj80 witness80 scaled80 1 vertices80 edges80 [17, 288, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code81 adj81 witness81 scaled81 2 vertices81 edges81 [17, 288, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code82 adj82 witness82 scaled82 4 vertices82 edges82 [17, 288, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code83 adj83 witness83 scaled83 4 vertices83 edges83 [17, 289, 289, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code84 adj84 witness84 scaled84 2 vertices84 edges84 [17, 289, 289, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0080To0085
