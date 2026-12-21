/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0200To0205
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

namespace ScoreK4From0200To0205

private def code200 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 0, 5].get⟩

private def adj200 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 9, 13], [1, 5], [4, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness200 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled200 : Vector Nat 14 := #v[0, 54, 94, 84, 22, 8, 6, 18, 32, 28, 12, 4, 12, 28]

private def vertices200 : Vector code200.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code200.extra 4))⟩]

private def edges200 : List (code200.Vertex × code200.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code200.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code200.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code200.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code200.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code200.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code200.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code200.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code200.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code200.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code200.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code200.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code200.extra 4))⟩, Sum.inl 3)]

private def code201 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 1, 4].get⟩

private def adj201 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 9], [8, 10, 13], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [2, 7], [3, 11], [10, 12], [11, 13], [3, 12]]

private def witness201 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled201 : Vector Nat 14 := #v[0, 27, 47, 37, 11, 4, 3, 9, 40, 16, 10, 1, 1, 10]

private def vertices201 : Vector code201.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code201.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code201.extra 4))⟩]

private def edges201 : List (code201.Vertex × code201.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code201.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code201.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code201.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code201.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code201.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code201.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code201.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code201.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code201.extra 4))⟩, Sum.inl 3)]

private def code202 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 2, 3].get⟩

private def adj202 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 10], [9, 11, 13], [1, 5], [4, 6], [5, 7], [6, 10], [2, 9], [3, 8], [2, 7], [3, 12], [11, 13], [3, 12]]

private def witness202 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (3, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (3, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (8, 2), (8, 2), (7, 2), (4, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled202 : Vector Nat 14 := #v[0, 54, 94, 61, 22, 8, 6, 18, 80, 72, 32, 11, 1, 11]

private def vertices202 : Vector code202.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code202.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code202.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code202.extra 4))⟩]

private def edges202 : List (code202.Vertex × code202.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code202.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code202.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code202.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code202.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code202.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code202.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code202.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code202.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code202.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code202.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code202.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code202.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code202.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code202.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code202.extra 4))⟩, Sum.inl 3)]

private def code203 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 6, 0, 4].get⟩

private def adj203 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 13], [2, 9, 12], [1, 5], [4, 6], [5, 7], [6, 8], [7, 13], [3, 10], [9, 11], [10, 12], [3, 11], [2, 8]]

private def witness203 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 2)], #v[(4, 1), (3, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 2), (7, 2), (6, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1)]]

private def scaled203 : Vector Nat 14 := #v[0, 58, 94, 74, 29, 17, 10, 14, 25, 20, 2, 2, 20, 37]

private def vertices203 : Vector code203.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code203.extra 2))⟩]

private def edges203 : List (code203.Vertex × code203.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code203.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code203.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code203.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code203.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code203.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code203.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code203.extra 4))⟩, Sum.inl 3)]

private def code204 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 6, 1, 3].get⟩

private def adj204 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 13], [8, 10, 12], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 13], [3, 11], [10, 12], [3, 11], [2, 9]]

private def witness204 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 2)], #v[(4, 1), (3, 1), (4, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (7, 2), (8, 4), (7, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 2), (8, 4), (7, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1)]]

private def scaled204 : Vector Nat 14 := #v[0, 116, 188, 122, 58, 34, 20, 28, 144, 50, 22, 2, 22, 74]

private def vertices204 : Vector code204.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code204.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code204.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code204.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code204.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code204.extra 2))⟩]

private def edges204 : List (code204.Vertex × code204.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code204.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code204.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code204.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code204.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code204.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code204.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code204.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code204.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code204.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code204.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 293, 560, 821],
  [16, 288, 293, 561, 820],
  [16, 288, 293, 562, 819],
  [16, 288, 294, 560, 820],
  [16, 288, 294, 561, 819]
]

macro "mostafaReplayScoreK4From0200To0205" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code200 adj200 witness200 scaled200 2 vertices200 edges200 [16, 288, 293, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code201 adj201 witness201 scaled201 1 vertices201 edges201 [16, 288, 293, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code202 adj202 witness202 scaled202 2 vertices202 edges202 [16, 288, 293, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code203 adj203 witness203 scaled203 2 vertices203 edges203 [16, 288, 294, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code204 adj204 witness204 scaled204 4 vertices204 edges204 [16, 288, 294, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0200To0205
