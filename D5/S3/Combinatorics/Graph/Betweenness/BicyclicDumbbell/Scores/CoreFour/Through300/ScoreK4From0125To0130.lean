/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0125To0130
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

namespace ScoreK4From0125To0130

private def code125 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 1, 5].get⟩

private def adj125 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [7, 8, 12], [1, 6], [2, 5], [2, 4], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness125 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled125 : Vector Nat 13 := #v[0, 24, 72, 32, 74, 4, 16, 72, 25, 11, 4, 11, 25]

private def vertices125 : Vector code125.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code125.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code125.extra 4))⟩]

private def edges125 : List (code125.Vertex × code125.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code125.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code125.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code125.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inl 3)]

private def code126 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 2, 4].get⟩

private def adj126 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [8, 9, 12], [1, 6], [2, 5], [2, 8], [4, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness126 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled126 : Vector Nat 13 := #v[0, 12, 36, 16, 33, 2, 8, 36, 35, 9, 1, 1, 9]

private def vertices126 : Vector code126.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code126.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code126.extra 4))⟩]

private def edges126 : List (code126.Vertex × code126.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code126.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code126.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code126.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code126.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code126.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code126.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code126.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inl 3)]

private def code127 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 3, 3].get⟩

private def adj127 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [9, 10, 12], [1, 6], [2, 5], [2, 8], [7, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness127 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (2, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled127 : Vector Nat 13 := #v[0, 24, 72, 32, 55, 4, 16, 72, 70, 64, 10, 1, 10]

private def vertices127 : Vector code127.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code127.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code127.extra 4))⟩]

private def edges127 : List (code127.Vertex × code127.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code127.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code127.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code127.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code127.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code127.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inl 3)]

private def code128 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 0, 5].get⟩

private def adj128 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 8, 12], [1, 6], [5, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness128 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (7, 4), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled128 : Vector Nat 13 := #v[0, 64, 154, 74, 148, 14, 22, 44, 50, 22, 8, 22, 50]

private def vertices128 : Vector code128.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code128.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code128.extra 4))⟩]

private def edges128 : List (code128.Vertex × code128.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code128.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code128.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inl 3)]

private def code129 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 1, 4].get⟩

private def adj129 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [8, 9, 12], [1, 6], [5, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness129 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled129 : Vector Nat 13 := #v[0, 32, 77, 37, 66, 7, 11, 22, 70, 18, 2, 2, 18]

private def vertices129 : Vector code129.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code129.extra 4))⟩]

private def edges129 : List (code129.Vertex × code129.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code129.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code129.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code129.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code129.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code129.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code129.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code129.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 290, 561, 821],
  [16, 289, 290, 562, 820],
  [16, 289, 290, 563, 819],
  [16, 289, 291, 560, 821],
  [16, 289, 291, 561, 820]
]

macro "mostafaReplayScoreK4From0125To0130" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code125 adj125 witness125 scaled125 2 vertices125 edges125 [16, 289, 290, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code126 adj126 witness126 scaled126 1 vertices126 edges126 [16, 289, 290, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code127 adj127 witness127 scaled127 2 vertices127 edges127 [16, 289, 290, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code128 adj128 witness128 scaled128 4 vertices128 edges128 [16, 289, 291, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code129 adj129 witness129 scaled129 2 vertices129 edges129 [16, 289, 291, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0125To0130
