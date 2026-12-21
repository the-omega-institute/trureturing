/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0190To0195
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

namespace ScoreK4From0190To0195

private def code190 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 5, 3].get⟩

private def adj190 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 6], [10, 11, 13], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9], [3, 12], [11, 13], [3, 12]]

private def witness190 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (8, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (1, 1), (7, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(2, 1), (1, 1), (0, 1), (6, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 1), (7, 1), (6, 1), (0, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (8, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(3, 2), (2, 2), (1, 1), (7, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (1, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (8, 2), (2, 2), (10, 4), (9, 2), (7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (7, 1), (1, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled190 : Vector Nat 14 := #v[0, 68, 148, 122, 4, 20, 160, 168, 168, 160, 144, 22, 2, 22]

private def vertices190 : Vector code190.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code190.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code190.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code190.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code190.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code190.extra 4))⟩]

private def edges190 : List (code190.Vertex × code190.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code190.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code190.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code190.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code190.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code190.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code190.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code190.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code190.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code190.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code190.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code190.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code190.extra 4))⟩, Sum.inl 3)]

private def code191 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 0, 7].get⟩

private def adj191 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 7, 13], [1, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness191 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (7, 2), (7, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled191 : Vector Nat 14 := #v[0, 42, 84, 93, 4, 2, 18, 39, 27, 15, 9, 15, 27, 39]

private def vertices191 : Vector code191.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code191.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code191.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code191.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code191.extra 4))⟩]

private def edges191 : List (code191.Vertex × code191.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code191.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code191.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code191.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code191.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code191.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code191.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code191.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code191.extra 4))⟩, Sum.inl 3)]

private def code192 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 1, 6].get⟩

private def adj192 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 7], [7, 8, 13], [1, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness192 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 1), (7, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled192 : Vector Nat 14 := #v[0, 21, 42, 45, 2, 1, 9, 42, 17, 10, 3, 3, 10, 17]

private def vertices192 : Vector code192.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code192.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code192.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code192.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code192.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code192.extra 4))⟩]

private def edges192 : List (code192.Vertex × code192.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code192.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code192.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code192.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code192.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code192.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code192.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code192.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code192.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code192.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code192.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code192.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code192.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code192.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code192.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code192.extra 4))⟩, Sum.inl 3)]

private def code193 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 2, 5].get⟩

private def adj193 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 7], [8, 9, 13], [1, 5], [4, 6], [2, 5], [2, 8], [3, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness193 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (8, 2), (8, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled193 : Vector Nat 14 := #v[0, 42, 84, 84, 4, 2, 18, 84, 84, 28, 12, 4, 12, 28]

private def vertices193 : Vector code193.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code193.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code193.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code193.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code193.extra 4))⟩]

private def edges193 : List (code193.Vertex × code193.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code193.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code193.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code193.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code193.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code193.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code193.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code193.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code193.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code193.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code193.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code193.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code193.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code193.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code193.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code193.extra 4))⟩, Sum.inl 3)]

private def code194 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 3, 4].get⟩

private def adj194 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 7], [9, 10, 13], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [3, 8], [3, 11], [10, 12], [11, 13], [3, 12]]

private def witness194 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled194 : Vector Nat 14 := #v[0, 21, 42, 37, 2, 1, 9, 42, 42, 40, 10, 1, 1, 10]

private def vertices194 : Vector code194.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code194.extra 4))⟩]

private def edges194 : List (code194.Vertex × code194.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code194.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code194.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code194.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code194.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code194.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code194.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code194.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code194.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code194.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code194.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code194.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code194.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code194.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 290, 565, 819],
  [16, 288, 291, 560, 823],
  [16, 288, 291, 561, 822],
  [16, 288, 291, 562, 821],
  [16, 288, 291, 563, 820]
]

macro "mostafaReplayScoreK4From0190To0195" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code190 adj190 witness190 scaled190 4 vertices190 edges190 [16, 288, 290, 565, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code191 adj191 witness191 scaled191 2 vertices191 edges191 [16, 288, 291, 560, 823]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code192 adj192 witness192 scaled192 1 vertices192 edges192 [16, 288, 291, 561, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code193 adj193 witness193 scaled193 2 vertices193 edges193 [16, 288, 291, 562, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code194 adj194 witness194 scaled194 1 vertices194 edges194 [16, 288, 291, 563, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0190To0195
