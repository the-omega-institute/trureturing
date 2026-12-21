/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0260To0265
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

namespace ScoreK4From0260To0265

private def code260 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 0, 6].get⟩

private def adj260 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 8, 13], [2, 7], [3, 6], [5, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness260 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled260 : Vector Nat 14 := #v[0, 12, 23, 43, 24, 45, 3, 8, 17, 10, 3, 3, 10, 17]

private def vertices260 : Vector code260.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code260.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code260.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code260.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code260.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code260.extra 4))⟩]

private def edges260 : List (code260.Vertex × code260.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code260.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code260.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code260.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code260.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code260.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code260.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code260.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code260.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code260.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code260.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code260.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code260.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code260.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code260.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code260.extra 4))⟩, Sum.inl 3)]

private def code261 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 1, 5].get⟩

private def adj261 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [8, 9, 13], [2, 7], [3, 6], [3, 5], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness261 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled261 : Vector Nat 14 := #v[0, 24, 46, 86, 48, 84, 6, 16, 84, 28, 12, 4, 12, 28]

private def vertices261 : Vector code261.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code261.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code261.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code261.extra 4))⟩]

private def edges261 : List (code261.Vertex × code261.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code261.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code261.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code261.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code261.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code261.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code261.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code261.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code261.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code261.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code261.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code261.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code261.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code261.extra 4))⟩, Sum.inl 3)]

private def code262 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 2, 4].get⟩

private def adj262 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [9, 10, 13], [2, 7], [3, 6], [3, 9], [5, 8], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness262 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled262 : Vector Nat 14 := #v[0, 12, 23, 43, 24, 37, 3, 8, 42, 40, 10, 1, 1, 10]

private def vertices262 : Vector code262.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code262.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code262.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code262.extra 4))⟩]

private def edges262 : List (code262.Vertex × code262.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code262.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code262.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code262.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code262.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code262.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code262.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code262.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code262.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code262.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code262.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code262.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code262.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code262.extra 4))⟩, Sum.inl 3)]

private def code263 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 3, 3].get⟩

private def adj263 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [10, 11, 13], [2, 7], [3, 6], [3, 9], [8, 10], [5, 9], [5, 12], [11, 13], [5, 12]]

private def witness263 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (8, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (8, 2), (6, 2), (7, 2), (2, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled263 : Vector Nat 14 := #v[0, 24, 46, 86, 48, 61, 6, 16, 84, 80, 72, 11, 1, 11]

private def vertices263 : Vector code263.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code263.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code263.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code263.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code263.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code263.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code263.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code263.extra 4))⟩]

private def edges263 : List (code263.Vertex × code263.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code263.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code263.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code263.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code263.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code263.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code263.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code263.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code263.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code263.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code263.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code263.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code263.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code263.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code263.extra 4))⟩, Sum.inl 3)]

private def code264 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 0, 5].get⟩

private def adj264 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 9, 13], [2, 7], [6, 8], [3, 7], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness264 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (7, 4), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled264 : Vector Nat 14 := #v[0, 48, 108, 180, 104, 168, 20, 24, 44, 56, 24, 8, 24, 56]

private def vertices264 : Vector code264.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code264.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code264.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code264.extra 4))⟩]

private def edges264 : List (code264.Vertex × code264.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code264.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code264.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code264.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code264.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code264.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code264.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code264.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code264.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code264.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code264.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code264.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code264.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code264.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 289, 290, 560, 822],
  [17, 289, 290, 561, 821],
  [17, 289, 290, 562, 820],
  [17, 289, 290, 563, 819],
  [17, 289, 291, 560, 821]
]

macro "mostafaReplayScoreK4From0260To0265" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code260 adj260 witness260 scaled260 1 vertices260 edges260 [17, 289, 290, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code261 adj261 witness261 scaled261 2 vertices261 edges261 [17, 289, 290, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code262 adj262 witness262 scaled262 1 vertices262 edges262 [17, 289, 290, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code263 adj263 witness263 scaled263 2 vertices263 edges263 [17, 289, 290, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code264 adj264 witness264 scaled264 4 vertices264 edges264 [17, 289, 291, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0260To0265
