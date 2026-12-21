/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0280To0285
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

namespace ScoreK4From0280To0285

private def code280 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 3, 3].get⟩

private def adj280 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [10, 11, 13], [2, 7], [4, 6], [4, 9], [8, 10], [5, 9], [5, 12], [11, 13], [5, 12]]

private def witness280 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (8, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (7, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (6, 2), (2, 2), (8, 4), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled280 : Vector Nat 14 := #v[0, 48, 136, 88, 176, 122, 8, 16, 168, 160, 144, 22, 2, 22]

private def vertices280 : Vector code280.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code280.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code280.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code280.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code280.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code280.extra 4))⟩]

private def edges280 : List (code280.Vertex × code280.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code280.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code280.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code280.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code280.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code280.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code280.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code280.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code280.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code280.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code280.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code280.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code280.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code280.extra 4))⟩, Sum.inl 3)]

private def code281 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 0, 5].get⟩

private def adj281 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 9, 13], [2, 7], [6, 8], [4, 7], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness281 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (3, 2), (6, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled281 : Vector Nat 14 := #v[0, 24, 74, 44, 92, 84, 8, 2, 14, 28, 12, 4, 12, 28]

private def vertices281 : Vector code281.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code281.extra 4))⟩]

private def edges281 : List (code281.Vertex × code281.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code281.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code281.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code281.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code281.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code281.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code281.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code281.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code281.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code281.extra 4))⟩, Sum.inl 3)]

private def code282 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 1, 4].get⟩

private def adj282 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [9, 10, 13], [2, 7], [6, 8], [4, 7], [4, 5], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness282 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled282 : Vector Nat 14 := #v[0, 12, 37, 22, 46, 37, 4, 1, 7, 40, 10, 1, 1, 10]

private def vertices282 : Vector code282.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code282.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code282.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code282.extra 4))⟩]

private def edges282 : List (code282.Vertex × code282.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code282.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code282.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code282.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code282.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code282.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code282.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code282.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code282.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code282.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code282.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code282.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code282.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code282.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code282.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code282.extra 4))⟩, Sum.inl 3)]

private def code283 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 2, 3].get⟩

private def adj283 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [10, 11, 13], [2, 7], [6, 8], [4, 7], [4, 10], [5, 9], [5, 12], [11, 13], [5, 12]]

private def witness283 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled283 : Vector Nat 14 := #v[0, 24, 74, 44, 92, 61, 8, 2, 14, 80, 72, 11, 1, 11]

private def vertices283 : Vector code283.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code283.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code283.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code283.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code283.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code283.extra 4))⟩]

private def edges283 : List (code283.Vertex × code283.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code283.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code283.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code283.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code283.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code283.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code283.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code283.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code283.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code283.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code283.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code283.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code283.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code283.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code283.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code283.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code283.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code283.extra 4))⟩, Sum.inl 3)]

private def code284 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 4, 0, 4].get⟩

private def adj284 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 10, 13], [2, 7], [6, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness284 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled284 : Vector Nat 14 := #v[0, 24, 79, 44, 93, 74, 18, 7, 9, 22, 20, 2, 2, 20]

private def vertices284 : Vector code284.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code284.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code284.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code284.extra 4))⟩]

private def edges284 : List (code284.Vertex × code284.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code284.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code284.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code284.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code284.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code284.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code284.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code284.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code284.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code284.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code284.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code284.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code284.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code284.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code284.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 288, 290, 563, 819],
  [18, 288, 291, 560, 821],
  [18, 288, 291, 561, 820],
  [18, 288, 291, 562, 819],
  [18, 288, 292, 560, 820]
]

macro "mostafaReplayScoreK4From0280To0285" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code280 adj280 witness280 scaled280 4 vertices280 edges280 [18, 288, 290, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code281 adj281 witness281 scaled281 2 vertices281 edges281 [18, 288, 291, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code282 adj282 witness282 scaled282 1 vertices282 edges282 [18, 288, 291, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code283 adj283 witness283 scaled283 2 vertices283 edges283 [18, 288, 291, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code284 adj284 witness284 scaled284 2 vertices284 edges284 [18, 288, 292, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0280To0285
