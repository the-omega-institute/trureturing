/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0085To0090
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

namespace ScoreK4From0085To0090

private def code85 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 2, 3].get⟩

private def adj85 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [8, 9, 11], [2, 3], [3, 8], [5, 7], [5, 10], [9, 11], [5, 10]]

private def witness85 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (7, 4), (5, 2), (6, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled85 : Vector Nat 12 := #v[0, 40, 74, 122, 42, 98, 42, 120, 112, 18, 2, 18]

private def vertices85 : Vector code85.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code85.extra 4))⟩]

private def edges85 : List (code85.Vertex × code85.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code85.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code85.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code85.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inl 3)]

private def code86 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 0, 4].get⟩

private def adj86 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 8, 11], [2, 7], [3, 6], [5, 9], [8, 10], [9, 11], [5, 10]]

private def witness86 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled86 : Vector Nat 12 := #v[0, 10, 19, 31, 18, 29, 3, 6, 8, 1, 1, 8]

private def vertices86 : Vector code86.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code86.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code86.extra 4))⟩]

private def edges86 : List (code86.Vertex × code86.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code86.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code86.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inl 3)]

private def code87 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 1, 3].get⟩

private def adj87 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [8, 9, 11], [2, 7], [3, 6], [3, 5], [5, 10], [9, 11], [5, 10]]

private def witness87 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled87 : Vector Nat 12 := #v[0, 20, 38, 62, 36, 49, 6, 12, 56, 9, 1, 9]

private def vertices87 : Vector code87.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code87.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code87.extra 4))⟩]

private def edges87 : List (code87.Vertex × code87.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code87.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code87.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code87.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code87.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code87.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inl 3)]

private def code88 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 0, 3].get⟩

private def adj88 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 9, 11], [2, 7], [6, 8], [3, 7], [5, 10], [9, 11], [5, 10]]

private def witness88 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled88 : Vector Nat 12 := #v[0, 40, 88, 124, 76, 98, 20, 20, 32, 18, 2, 18]

private def vertices88 : Vector code88.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code88.extra 4))⟩]

private def edges88 : List (code88.Vertex × code88.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code88.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code88.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code88.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code88.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code88.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inl 3)]

private def code89 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 0, 3].get⟩

private def adj89 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 8], [2, 6], [3, 9, 11], [3, 4], [2, 8], [3, 7], [5, 10], [9, 11], [5, 10]]

private def witness89 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (6, 4), (3, 2), (5, 2), (2, 2), (4, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled89 : Vector Nat 12 := #v[0, 40, 80, 120, 44, 98, 52, 44, 52, 18, 2, 18]

private def vertices89 : Vector code89.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code89.extra 4))⟩]

private def edges89 : List (code89.Vertex × code89.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code89.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code89.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code89.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code89.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 289, 289, 562, 819],
  [17, 289, 290, 560, 820],
  [17, 289, 290, 561, 819],
  [17, 289, 291, 560, 819],
  [17, 290, 290, 560, 819]
]

macro "mostafaReplayScoreK4From0085To0090" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code85 adj85 witness85 scaled85 4 vertices85 edges85 [17, 289, 289, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code86 adj86 witness86 scaled86 1 vertices86 edges86 [17, 289, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code87 adj87 witness87 scaled87 2 vertices87 edges87 [17, 289, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code88 adj88 witness88 scaled88 4 vertices88 edges88 [17, 289, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code89 adj89 witness89 scaled89 4 vertices89 edges89 [17, 290, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0085To0090
