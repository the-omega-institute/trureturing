/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0310To0315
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

namespace ScoreK4From0310To0315

private def code310 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 2, 1, 3].get⟩

private def adj310 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 10], [2, 4], [10, 11, 13], [2, 3], [2, 9], [4, 8], [4, 6], [6, 12], [11, 13], [6, 12]]

private def witness310 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (8, 1), (3, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (7, 1), (2, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (6, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (0, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (1, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 2), (5, 2), (2, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (1, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled310 : Vector Nat 14 := #v[0, 24, 74, 44, 82, 60, 61, 60, 10, 12, 72, 11, 1, 11]

private def vertices310 : Vector code310.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code310.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code310.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code310.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code310.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code310.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code310.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code310.extra 4))⟩]

private def edges310 : List (code310.Vertex × code310.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code310.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code310.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code310.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code310.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code310.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code310.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code310.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code310.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code310.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code310.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code310.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code310.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code310.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code310.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code310.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code310.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code310.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code310.extra 4))⟩, Sum.inl 3)]

private def code311 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 3, 0, 3].get⟩

private def adj311 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 10], [2, 4], [4, 11, 13], [2, 3], [2, 9], [8, 10], [4, 9], [6, 12], [11, 13], [6, 12]]

private def witness311 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 2), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (2, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 2), (4, 2), (2, 2), (6, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled311 : Vector Nat 14 := #v[0, 48, 160, 88, 160, 120, 122, 120, 32, 24, 32, 22, 2, 22]

private def vertices311 : Vector code311.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code311.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code311.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code311.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code311.extra 4))⟩]

private def edges311 : List (code311.Vertex × code311.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code311.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code311.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code311.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code311.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code311.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code311.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code311.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code311.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code311.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code311.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code311.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code311.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code311.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code311.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code311.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code311.extra 4))⟩, Sum.inl 3)]

private def code312 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 2, 2, 0, 3].get⟩

private def adj312 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [6, 7, 10], [2, 7], [4, 11, 13], [4, 5], [2, 3], [2, 10], [4, 9], [6, 12], [11, 13], [6, 12]]

private def witness312 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 2), (5, 1), (8, 2), (6, 1), (3, 1), (5, 1), (6, 1), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 2), (4, 1), (7, 2), (5, 1), (2, 1), (4, 1), (5, 1), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 2), (3, 1), (6, 2), (4, 1), (1, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (6, 4), (8, 4), (3, 2), (5, 2), (2, 2), (4, 2), (7, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled312 : Vector Nat 14 := #v[0, 48, 152, 88, 152, 72, 122, 72, 120, 72, 72, 22, 2, 22]

private def vertices312 : Vector code312.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code312.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code312.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code312.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code312.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code312.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code312.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code312.extra 4))⟩]

private def edges312 : List (code312.Vertex × code312.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code312.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code312.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code312.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code312.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code312.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code312.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code312.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code312.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code312.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code312.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code312.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code312.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code312.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code312.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code312.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code312.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code312.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code312.extra 4))⟩, Sum.inl 3)]

private def code313 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 2, 0, 4].get⟩

private def adj313 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 8], [4, 10, 13], [3, 9], [2, 8], [4, 7], [2, 6], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness313 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 2), (4, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 2), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 2), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (2, 1), (4, 2), (1, 1), (0, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 2), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 2), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled313 : Vector Nat 14 := #v[0, 24, 86, 44, 86, 74, 60, 6, 6, 72, 20, 2, 2, 20]

private def vertices313 : Vector code313.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code313.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code313.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code313.extra 4))⟩]

private def edges313 : List (code313.Vertex × code313.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code313.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code313.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code313.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code313.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code313.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code313.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code313.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code313.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code313.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code313.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code313.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code313.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code313.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code313.extra 4))⟩, Sum.inl 3)]

private def code314 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 2, 1, 3].get⟩

private def adj314 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 8, 10], [10, 11, 13], [3, 9], [2, 8], [4, 7], [2, 6], [4, 5], [5, 12], [11, 13], [5, 12]]

private def witness314 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 2), (4, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 2), (3, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 2), (2, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (0, 1), (5, 1), (4, 2), (3, 1), (4, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 2), (1, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (3, 1), (4, 2), (1, 1), (0, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 2), (0, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (1, 1), (6, 1), (5, 2), (4, 1), (5, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (4, 2), (2, 2), (7, 2), (6, 4), (5, 2), (6, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (1, 1), (6, 1), (5, 2), (4, 1), (5, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled314 : Vector Nat 14 := #v[0, 48, 172, 88, 172, 122, 120, 12, 12, 144, 144, 22, 2, 22]

private def vertices314 : Vector code314.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code314.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code314.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code314.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code314.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code314.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code314.extra 4))⟩]

private def edges314 : List (code314.Vertex × code314.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code314.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code314.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code314.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code314.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code314.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code314.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code314.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code314.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code314.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code314.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code314.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code314.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code314.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code314.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [19, 289, 290, 561, 819],
  [19, 289, 291, 560, 819],
  [19, 290, 290, 560, 819],
  [20, 288, 290, 560, 820],
  [20, 288, 290, 561, 819]
]

macro "mostafaReplayScoreK4From0310To0315" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code310 adj310 witness310 scaled310 2 vertices310 edges310 [19, 289, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code311 adj311 witness311 scaled311 4 vertices311 edges311 [19, 289, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code312 adj312 witness312 scaled312 4 vertices312 edges312 [19, 290, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code313 adj313 witness313 scaled313 2 vertices313 edges313 [20, 288, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code314 adj314 witness314 scaled314 4 vertices314 edges314 [20, 288, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0310To0315
