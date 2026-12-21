/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0220To0225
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

namespace ScoreK4From0220To0225

private def code220 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 3, 3].get⟩

private def adj220 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [10, 11, 13], [1, 6], [5, 7], [2, 6], [2, 9], [8, 10], [4, 9], [4, 12], [11, 13], [4, 12]]

private def witness220 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (7, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (2, 2), (9, 4), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled220 : Vector Nat 14 := #v[0, 70, 178, 84, 122, 14, 24, 50, 168, 160, 144, 22, 2, 22]

private def vertices220 : Vector code220.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code220.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code220.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code220.extra 4))⟩]

private def edges220 : List (code220.Vertex × code220.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code220.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code220.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code220.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code220.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code220.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code220.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code220.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code220.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code220.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code220.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code220.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code220.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code220.extra 4))⟩, Sum.inl 3)]

private def code221 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 0, 5].get⟩

private def adj221 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 9, 13], [1, 6], [5, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness221 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (7, 2), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled221 : Vector Nat 14 := #v[0, 42, 92, 46, 84, 10, 8, 18, 30, 28, 12, 4, 12, 28]

private def vertices221 : Vector code221.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code221.extra 4))⟩]

private def edges221 : List (code221.Vertex × code221.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code221.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code221.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code221.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code221.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code221.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code221.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code221.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code221.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code221.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code221.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code221.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code221.extra 4))⟩, Sum.inl 3)]

private def code222 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 1, 4].get⟩

private def adj222 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [9, 10, 13], [1, 6], [5, 7], [6, 8], [2, 7], [2, 4], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness222 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled222 : Vector Nat 14 := #v[0, 21, 46, 23, 37, 5, 4, 9, 15, 40, 10, 1, 1, 10]

private def vertices222 : Vector code222.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code222.extra 4))⟩]

private def edges222 : List (code222.Vertex × code222.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code222.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code222.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code222.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code222.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code222.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code222.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code222.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code222.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code222.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code222.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code222.extra 4))⟩, Sum.inl 3)]

private def code223 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 2, 3].get⟩

private def adj223 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [10, 11, 13], [1, 6], [5, 7], [6, 8], [2, 7], [2, 10], [4, 9], [4, 12], [11, 13], [4, 12]]

private def witness223 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (8, 2), (8, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled223 : Vector Nat 14 := #v[0, 42, 92, 46, 61, 10, 8, 18, 30, 80, 72, 11, 1, 11]

private def vertices223 : Vector code223.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code223.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code223.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code223.extra 4))⟩]

private def edges223 : List (code223.Vertex × code223.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code223.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code223.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code223.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code223.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code223.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code223.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code223.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code223.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code223.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code223.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code223.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code223.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code223.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code223.extra 4))⟩, Sum.inl 3)]

private def code224 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 5, 0, 4].get⟩

private def adj224 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 10, 13], [1, 6], [5, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness224 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled224 : Vector Nat 14 := #v[0, 48, 92, 49, 74, 19, 12, 15, 24, 35, 20, 2, 2, 20]

private def vertices224 : Vector code224.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code224.extra 4))⟩]

private def edges224 : List (code224.Vertex × code224.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code224.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code224.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code224.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code224.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code224.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code224.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code224.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code224.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code224.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code224.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code224.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code224.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 291, 563, 819],
  [16, 289, 292, 560, 821],
  [16, 289, 292, 561, 820],
  [16, 289, 292, 562, 819],
  [16, 289, 293, 560, 820]
]

macro "mostafaReplayScoreK4From0220To0225" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code220 adj220 witness220 scaled220 4 vertices220 edges220 [16, 289, 291, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code221 adj221 witness221 scaled221 2 vertices221 edges221 [16, 289, 292, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code222 adj222 witness222 scaled222 1 vertices222 edges222 [16, 289, 292, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code223 adj223 witness223 scaled223 2 vertices223 edges223 [16, 289, 292, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code224 adj224 witness224 scaled224 2 vertices224 edges224 [16, 289, 293, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0220To0225
