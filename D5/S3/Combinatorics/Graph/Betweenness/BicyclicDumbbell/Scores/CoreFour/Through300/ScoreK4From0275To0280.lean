/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0275To0280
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

namespace ScoreK4From0275To0280

private def code275 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 4, 0, 3].get⟩

private def adj275 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 10], [2, 6], [3, 11, 13], [3, 4], [2, 8], [7, 9], [8, 10], [3, 9], [5, 12], [11, 13], [5, 12]]

private def witness275 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (7, 4), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled275 : Vector Nat 14 := #v[0, 48, 114, 166, 94, 122, 102, 38, 38, 46, 58, 22, 2, 22]

private def vertices275 : Vector code275.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code275.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code275.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code275.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code275.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code275.extra 4))⟩]

private def edges275 : List (code275.Vertex × code275.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code275.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code275.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code275.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code275.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code275.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code275.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code275.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code275.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code275.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code275.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code275.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code275.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code275.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code275.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code275.extra 4))⟩, Sum.inl 3)]

private def code276 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 3, 3, 0, 3].get⟩

private def adj276 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 8], [5, 7, 10], [2, 6], [3, 11, 13], [4, 7], [3, 6], [2, 9], [8, 10], [3, 9], [5, 12], [11, 13], [5, 12]]

private def witness276 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 2), (3, 1), (7, 2), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 2), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(6, 2), (5, 2), (4, 2), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (7, 4), (3, 2), (6, 2), (2, 2), (5, 2), (4, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled276 : Vector Nat 14 := #v[0, 48, 106, 162, 62, 122, 70, 78, 62, 70, 78, 22, 2, 22]

private def vertices276 : Vector code276.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code276.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code276.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code276.extra 4))⟩]

private def edges276 : List (code276.Vertex × code276.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code276.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code276.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code276.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code276.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code276.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code276.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code276.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code276.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code276.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code276.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code276.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code276.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code276.extra 4))⟩, Sum.inl 3)]

private def code277 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 0, 6].get⟩

private def adj277 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 8, 13], [2, 7], [4, 6], [5, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness277 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (3, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled277 : Vector Nat 14 := #v[0, 24, 68, 44, 88, 90, 4, 8, 34, 20, 6, 6, 20, 34]

private def vertices277 : Vector code277.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code277.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code277.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code277.extra 4))⟩]

private def edges277 : List (code277.Vertex × code277.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code277.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code277.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code277.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code277.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code277.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code277.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code277.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code277.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code277.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code277.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code277.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code277.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code277.extra 4))⟩, Sum.inl 3)]

private def code278 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 1, 5].get⟩

private def adj278 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [8, 9, 13], [2, 7], [4, 6], [4, 5], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness278 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (3, 2), (7, 4), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled278 : Vector Nat 14 := #v[0, 48, 136, 88, 176, 168, 8, 16, 168, 56, 24, 8, 24, 56]

private def vertices278 : Vector code278.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code278.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code278.extra 4))⟩]

private def edges278 : List (code278.Vertex × code278.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code278.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code278.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code278.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code278.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code278.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code278.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code278.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code278.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code278.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code278.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code278.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code278.extra 4))⟩, Sum.inl 3)]

private def code279 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 2, 4].get⟩

private def adj279 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [9, 10, 13], [2, 7], [4, 6], [4, 9], [5, 8], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness279 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled279 : Vector Nat 14 := #v[0, 24, 68, 44, 88, 74, 4, 8, 84, 80, 20, 2, 2, 20]

private def vertices279 : Vector code279.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code279.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code279.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code279.extra 4))⟩]

private def edges279 : List (code279.Vertex × code279.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code279.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code279.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code279.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code279.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code279.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code279.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code279.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code279.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code279.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code279.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code279.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code279.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code279.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 290, 292, 560, 819],
  [17, 291, 291, 560, 819],
  [18, 288, 290, 560, 822],
  [18, 288, 290, 561, 821],
  [18, 288, 290, 562, 820]
]

macro "mostafaReplayScoreK4From0275To0280" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code275 adj275 witness275 scaled275 4 vertices275 edges275 [17, 290, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code276 adj276 witness276 scaled276 4 vertices276 edges276 [17, 291, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code277 adj277 witness277 scaled277 2 vertices277 edges277 [18, 288, 290, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code278 adj278 witness278 scaled278 4 vertices278 edges278 [18, 288, 290, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code279 adj279 witness279 scaled279 2 vertices279 edges279 [18, 288, 290, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0275To0280
