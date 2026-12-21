/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0020To0025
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

namespace ScoreK4From0020To0025

private def code20 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 2, 3].get⟩

private def adj20 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 5, 6], [7, 8, 10], [1, 5], [2, 4], [2, 7], [3, 6], [3, 9], [8, 10], [3, 9]]

private def witness20 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled20 : Vector Nat 11 := #v[0, 50, 100, 86, 4, 14, 100, 96, 16, 2, 16]

private def vertices20 : Vector code20.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code20.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code20.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code20.extra 4))⟩]

private def edges20 : List (code20.Vertex × code20.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code20.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code20.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code20.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code20.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code20.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code20.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code20.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code20.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code20.extra 4))⟩, Sum.inl 3)]

private def code21 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 0, 4].get⟩

private def adj21 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 7, 10], [1, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [3, 9]]

private def witness21 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled21 : Vector Nat 11 := #v[0, 15, 27, 25, 2, 1, 6, 7, 1, 1, 7]

private def vertices21 : Vector code21.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code21.extra 4))⟩]

private def edges21 : List (code21.Vertex × code21.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code21.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code21.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code21.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code21.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code21.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code21.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code21.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inl 3)]

private def code22 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 1, 3].get⟩

private def adj22 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 6, 7], [7, 8, 10], [1, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [3, 9]]

private def witness22 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled22 : Vector Nat 11 := #v[0, 30, 54, 43, 4, 2, 12, 48, 8, 1, 8]

private def vertices22 : Vector code22.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code22.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code22.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code22.extra 4))⟩]

private def edges22 : List (code22.Vertex × code22.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code22.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code22.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code22.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code22.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code22.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code22.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code22.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code22.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code22.extra 4))⟩, Sum.inl 3)]

private def code23 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 0, 3].get⟩

private def adj23 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 8, 10], [1, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [3, 9]]

private def witness23 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled23 : Vector Nat 11 := #v[0, 68, 110, 86, 22, 10, 16, 34, 16, 2, 16]

private def vertices23 : Vector code23.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code23.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code23.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code23.extra 4))⟩]

private def edges23 : List (code23.Vertex × code23.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code23.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code23.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code23.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code23.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code23.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code23.extra 4))⟩, Sum.inl 3)]

private def code24 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 0, 5].get⟩

private def adj24 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 5], [1, 2], [2, 6, 10], [1, 2], [4, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness24 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 4), (6, 4), (4, 2), (5, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled24 : Vector Nat 11 := #v[0, 38, 98, 28, 108, 28, 38, 18, 8, 18, 38]

private def vertices24 : Vector code24.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code24.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code24.extra 4))⟩]

private def edges24 : List (code24.Vertex × code24.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code24.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code24.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code24.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code24.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code24.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code24.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code24.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 290, 562, 819],
  [16, 288, 291, 560, 820],
  [16, 288, 291, 561, 819],
  [16, 288, 292, 560, 819],
  [16, 289, 289, 560, 821]
]

macro "mostafaReplayScoreK4From0020To0025" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code20 adj20 witness20 scaled20 4 vertices20 edges20 [16, 288, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code21 adj21 witness21 scaled21 1 vertices21 edges21 [16, 288, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code22 adj22 witness22 scaled22 2 vertices22 edges22 [16, 288, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code23 adj23 witness23 scaled23 4 vertices23 edges23 [16, 288, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code24 adj24 witness24 scaled24 4 vertices24 edges24 [16, 289, 289, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0020To0025
