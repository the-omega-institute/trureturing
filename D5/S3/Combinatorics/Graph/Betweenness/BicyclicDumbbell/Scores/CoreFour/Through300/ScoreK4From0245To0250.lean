/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0245To0250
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

namespace ScoreK4From0245To0250

private def code245 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 0, 6].get⟩

private def adj245 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 8, 13], [2, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness245 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled245 : Vector Nat 14 := #v[0, 12, 30, 45, 45, 3, 1, 8, 17, 10, 3, 3, 10, 17]

private def vertices245 : Vector code245.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code245.extra 4))⟩]

private def edges245 : List (code245.Vertex × code245.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code245.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code245.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code245.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code245.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code245.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code245.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code245.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code245.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code245.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code245.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code245.extra 4))⟩, Sum.inl 3)]

private def code246 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 1, 5].get⟩

private def adj246 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [8, 9, 13], [2, 6], [5, 7], [3, 6], [3, 4], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness246 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (3, 2), (7, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled246 : Vector Nat 14 := #v[0, 24, 60, 90, 84, 6, 2, 16, 84, 28, 12, 4, 12, 28]

private def vertices246 : Vector code246.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code246.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code246.extra 4))⟩]

private def edges246 : List (code246.Vertex × code246.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code246.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code246.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code246.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code246.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code246.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code246.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code246.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code246.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code246.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code246.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code246.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code246.extra 4))⟩, Sum.inl 3)]

private def code247 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 2, 4].get⟩

private def adj247 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [9, 10, 13], [2, 6], [5, 7], [3, 6], [3, 9], [4, 8], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness247 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled247 : Vector Nat 14 := #v[0, 12, 30, 45, 37, 3, 1, 8, 42, 40, 10, 1, 1, 10]

private def vertices247 : Vector code247.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code247.extra 4))⟩]

private def edges247 : List (code247.Vertex × code247.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code247.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code247.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code247.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code247.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code247.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code247.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code247.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code247.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code247.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code247.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code247.extra 4))⟩, Sum.inl 3)]

private def code248 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 3, 3].get⟩

private def adj248 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [10, 11, 13], [2, 6], [5, 7], [3, 6], [3, 9], [8, 10], [4, 9], [4, 12], [11, 13], [4, 12]]

private def witness248 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (7, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (6, 2), (2, 2), (8, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled248 : Vector Nat 14 := #v[0, 24, 60, 90, 61, 6, 2, 16, 84, 80, 72, 11, 1, 11]

private def vertices248 : Vector code248.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code248.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code248.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code248.extra 4))⟩]

private def edges248 : List (code248.Vertex × code248.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code248.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code248.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code248.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code248.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code248.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code248.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code248.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code248.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code248.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code248.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code248.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code248.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code248.extra 4))⟩, Sum.inl 3)]

private def code249 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 0, 5].get⟩

private def adj249 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 9, 13], [2, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness249 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (7, 4), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled249 : Vector Nat 14 := #v[0, 48, 132, 188, 168, 32, 12, 20, 48, 56, 24, 8, 24, 56]

private def vertices249 : Vector code249.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code249.extra 4))⟩]

private def edges249 : List (code249.Vertex × code249.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code249.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code249.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code249.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code249.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code249.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code249.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code249.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code249.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code249.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code249.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code249.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 291, 560, 822],
  [17, 288, 291, 561, 821],
  [17, 288, 291, 562, 820],
  [17, 288, 291, 563, 819],
  [17, 288, 292, 560, 821]
]

macro "mostafaReplayScoreK4From0245To0250" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code245 adj245 witness245 scaled245 1 vertices245 edges245 [17, 288, 291, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code246 adj246 witness246 scaled246 2 vertices246 edges246 [17, 288, 291, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code247 adj247 witness247 scaled247 1 vertices247 edges247 [17, 288, 291, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code248 adj248 witness248 scaled248 2 vertices248 edges248 [17, 288, 291, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code249 adj249 witness249 scaled249 4 vertices249 edges249 [17, 288, 292, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0245To0250
