/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0180To0185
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

namespace ScoreK4From0180To0185

private def code180 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 0, 4].get⟩

private def adj180 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 8], [2, 4], [4, 9, 12], [2, 3], [2, 4], [6, 10], [9, 11], [10, 12], [6, 11]]

private def witness180 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (7, 2), (3, 1), (5, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (6, 2), (2, 1), (4, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (5, 2), (1, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (2, 1), (6, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (2, 1), (6, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled180 : Vector Nat 13 := #v[0, 22, 65, 40, 71, 30, 66, 54, 30, 18, 2, 2, 18]

private def vertices180 : Vector code180.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code180.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code180.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code180.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code180.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code180.extra 4))⟩]

private def edges180 : List (code180.Vertex × code180.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code180.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code180.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code180.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code180.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code180.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code180.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code180.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code180.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code180.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code180.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code180.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code180.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code180.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code180.extra 4))⟩, Sum.inl 3)]

private def code181 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 1, 3].get⟩

private def adj181 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 8, 9], [2, 4], [9, 10, 12], [2, 3], [2, 4], [4, 6], [6, 11], [10, 12], [6, 11]]

private def witness181 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (8, 2), (3, 1), (5, 1), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (7, 2), (2, 1), (4, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 2), (1, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (6, 2), (1, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (0, 1), (5, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (3, 1), (2, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (1, 1), (6, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (6, 4), (8, 4), (4, 2), (5, 2), (2, 2), (7, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (1, 1), (6, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled181 : Vector Nat 13 := #v[0, 44, 130, 80, 142, 60, 110, 108, 60, 128, 20, 2, 20]

private def vertices181 : Vector code181.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code181.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code181.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code181.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code181.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code181.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code181.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code181.extra 4))⟩]

private def edges181 : List (code181.Vertex × code181.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code181.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code181.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code181.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code181.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code181.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code181.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code181.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code181.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code181.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code181.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code181.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code181.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code181.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code181.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code181.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code181.extra 4))⟩, Sum.inl 3)]

private def code182 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 2, 0, 3].get⟩

private def adj182 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 10, 12], [2, 3], [2, 9], [4, 8], [6, 11], [10, 12], [6, 11]]

private def witness182 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 2), (4, 2), (2, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled182 : Vector Nat 13 := #v[0, 22, 66, 40, 66, 50, 55, 54, 10, 10, 10, 1, 10]

private def vertices182 : Vector code182.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code182.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code182.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code182.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code182.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code182.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code182.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code182.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code182.extra 4))⟩]

private def edges182 : List (code182.Vertex × code182.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code182.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code182.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code182.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code182.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code182.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code182.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code182.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code182.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code182.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code182.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code182.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code182.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code182.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code182.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code182.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code182.extra 4))⟩, Sum.inl 3)]

private def code183 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 2, 0, 3].get⟩

private def adj183 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 8], [4, 10, 12], [3, 9], [2, 8], [4, 7], [2, 6], [5, 11], [10, 12], [5, 11]]

private def witness183 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 2), (4, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 2), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (2, 1), (4, 2), (1, 1), (0, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 2), (2, 2), (6, 2), (5, 4), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled183 : Vector Nat 13 := #v[0, 44, 150, 80, 140, 110, 108, 12, 10, 128, 20, 2, 20]

private def vertices183 : Vector code183.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code183.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code183.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code183.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code183.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code183.extra 4))⟩]

private def edges183 : List (code183.Vertex × code183.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code183.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code183.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code183.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code183.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code183.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code183.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code183.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code183.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code183.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code183.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code183.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code183.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code183.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code183.extra 4))⟩, Sum.inl 3)]

private def code184 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 1, 1, 0, 3].get⟩

private def adj184 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 6, 8], [2, 4], [4, 10, 12], [3, 9], [2, 4], [2, 7], [6, 11], [10, 12], [6, 11]]

private def witness184 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 2), (6, 1), (8, 2), (3, 1), (6, 1), (4, 1), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 2), (5, 1), (7, 2), (2, 1), (5, 1), (3, 1), (8, 2), (9, 4), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (6, 2), (1, 1), (4, 1), (2, 1), (7, 2), (8, 4), (7, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (0, 1), (1, 1), (1, 1), (4, 2), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (0, 1), (5, 2), (2, 1), (4, 2), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (0, 1), (3, 1), (1, 1), (6, 2), (7, 4), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 2), (1, 1), (2, 1), (0, 1), (5, 2), (6, 4), (5, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (5, 2), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (5, 4), (8, 4), (3, 2), (4, 2), (2, 2), (7, 4), (4, 2), (6, 4), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (5, 2), (2, 2), (1, 1), (0, 1)]]

private def scaled184 : Vector Nat 13 := #v[0, 44, 142, 80, 130, 60, 110, 108, 60, 128, 20, 2, 20]

private def vertices184 : Vector code184.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code184.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code184.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code184.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code184.extra 4))⟩]

private def edges184 : List (code184.Vertex × code184.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code184.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code184.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code184.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code184.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code184.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code184.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code184.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code184.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code184.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code184.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code184.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code184.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code184.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [19, 289, 289, 560, 820],
  [19, 289, 289, 561, 819],
  [19, 289, 290, 560, 819],
  [20, 288, 290, 560, 819],
  [20, 289, 289, 560, 819]
]

macro "mostafaReplayScoreK4From0180To0185" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code180 adj180 witness180 scaled180 2 vertices180 edges180 [19, 289, 289, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code181 adj181 witness181 scaled181 4 vertices181 edges181 [19, 289, 289, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code182 adj182 witness182 scaled182 2 vertices182 edges182 [19, 289, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code183 adj183 witness183 scaled183 4 vertices183 edges183 [20, 288, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code184 adj184 witness184 scaled184 4 vertices184 edges184 [20, 289, 289, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0180To0185
