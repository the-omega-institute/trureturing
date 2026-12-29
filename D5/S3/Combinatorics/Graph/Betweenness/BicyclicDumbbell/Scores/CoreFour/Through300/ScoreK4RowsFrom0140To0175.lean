/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4RowsFrom0140To0175
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for 35 four-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK4From0140To0145

private def code140 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 3, 3, 0, 3].get⟩

private def adj140 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 7], [4, 6, 9], [1, 5], [2, 10, 12], [3, 6], [2, 5], [1, 8], [7, 9], [2, 8], [4, 11], [10, 12], [4, 11]]

private def witness140 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (3, 2), (6, 2), (2, 2), (5, 2), (4, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled140 : Vector Nat 13 := #v[0, 62, 146, 44, 110, 56, 68, 44, 56, 68, 20, 2, 20]

private def vertices140 : Vector code140.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code140.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code140.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code140.extra 4))⟩]

private def edges140 : List (code140.Vertex × code140.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code140.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code140.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code140.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code140.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code140.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code140.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code140.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code140.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code140.extra 4))⟩, Sum.inl 3)]

private def code141 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 0, 6].get⟩

private def adj141 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 7, 12], [2, 6], [3, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness141 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled141 : Vector Nat 13 := #v[0, 22, 48, 73, 78, 3, 8, 30, 18, 6, 6, 18, 30]

private def vertices141 : Vector code141.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code141.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code141.extra 4))⟩]

private def edges141 : List (code141.Vertex × code141.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code141.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code141.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code141.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code141.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code141.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code141.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code141.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code141.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code141.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code141.extra 4))⟩, Sum.inl 3)]

private def code142 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 1, 5].get⟩

private def adj142 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [7, 8, 12], [2, 6], [3, 5], [3, 4], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness142 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (3, 2), (7, 4), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled142 : Vector Nat 13 := #v[0, 44, 96, 146, 148, 6, 16, 144, 50, 22, 8, 22, 50]

private def vertices142 : Vector code142.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code142.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code142.extra 4))⟩]

private def edges142 : List (code142.Vertex × code142.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code142.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code142.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code142.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code142.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code142.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code142.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code142.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code142.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code142.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code142.extra 4))⟩, Sum.inl 3)]

private def code143 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 2, 4].get⟩

private def adj143 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [8, 9, 12], [2, 6], [3, 5], [3, 8], [4, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness143 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled143 : Vector Nat 13 := #v[0, 22, 48, 73, 66, 3, 8, 72, 70, 18, 2, 2, 18]

private def vertices143 : Vector code143.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code143.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code143.extra 4))⟩]

private def edges143 : List (code143.Vertex × code143.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code143.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code143.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code143.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code143.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code143.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code143.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code143.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code143.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code143.extra 4))⟩, Sum.inl 3)]

private def code144 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 3, 3].get⟩

private def adj144 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [9, 10, 12], [2, 6], [3, 5], [3, 8], [7, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness144 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (7, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (6, 2), (2, 2), (8, 4), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled144 : Vector Nat 13 := #v[0, 44, 96, 146, 110, 6, 16, 144, 140, 128, 20, 2, 20]

private def vertices144 : Vector code144.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code144.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code144.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code144.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code144.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code144.extra 4))⟩]

private def edges144 : List (code144.Vertex × code144.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code144.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code144.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code144.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code144.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code144.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code144.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code144.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code144.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code144.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code144.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 291, 291, 560, 819],
  [17, 288, 290, 560, 822],
  [17, 288, 290, 561, 821],
  [17, 288, 290, 562, 820],
  [17, 288, 290, 563, 819]
]

macro "mostafaReplayScoreK4From0140To0145" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code140 adj140 witness140 scaled140 4 vertices140 edges140 [16, 291, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code141 adj141 witness141 scaled141 2 vertices141 edges141 [17, 288, 290, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code142 adj142 witness142 scaled142 4 vertices142 edges142 [17, 288, 290, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code143 adj143 witness143 scaled143 2 vertices143 edges143 [17, 288, 290, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code144 adj144 witness144 scaled144 4 vertices144 edges144 [17, 288, 290, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0140To0145

namespace ScoreK4From0145To0150

private def code145 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 0, 5].get⟩

private def adj145 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 8, 12], [2, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness145 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled145 : Vector Nat 13 := #v[0, 22, 54, 78, 74, 6, 2, 14, 25, 11, 4, 11, 25]

private def vertices145 : Vector code145.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code145.extra 4))⟩]

private def edges145 : List (code145.Vertex × code145.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code145.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code145.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code145.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code145.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code145.extra 4))⟩, Sum.inl 3)]

private def code146 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 1, 4].get⟩

private def adj146 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [8, 9, 12], [2, 6], [5, 7], [3, 6], [3, 4], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness146 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled146 : Vector Nat 13 := #v[0, 11, 27, 39, 33, 3, 1, 7, 35, 9, 1, 1, 9]

private def vertices146 : Vector code146.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code146.extra 4))⟩]

private def edges146 : List (code146.Vertex × code146.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code146.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code146.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code146.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code146.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code146.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code146.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code146.extra 4))⟩, Sum.inl 3)]

private def code147 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 2, 3].get⟩

private def adj147 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [9, 10, 12], [2, 6], [5, 7], [3, 6], [3, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness147 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled147 : Vector Nat 13 := #v[0, 22, 54, 78, 55, 6, 2, 14, 70, 64, 10, 1, 10]

private def vertices147 : Vector code147.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code147.extra 4))⟩]

private def edges147 : List (code147.Vertex × code147.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code147.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code147.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code147.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code147.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code147.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code147.extra 4))⟩, Sum.inl 3)]

private def code148 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 0, 4].get⟩

private def adj148 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 9, 12], [2, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness148 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled148 : Vector Nat 13 := #v[0, 22, 59, 80, 66, 15, 6, 9, 21, 18, 2, 2, 18]

private def vertices148 : Vector code148.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code148.extra 4))⟩]

private def edges148 : List (code148.Vertex × code148.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code148.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code148.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code148.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code148.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code148.extra 4))⟩, Sum.inl 3)]

private def code149 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 1, 3].get⟩

private def adj149 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [9, 10, 12], [2, 6], [5, 7], [6, 8], [3, 7], [3, 4], [4, 11], [10, 12], [4, 11]]

private def witness149 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled149 : Vector Nat 13 := #v[0, 44, 118, 160, 110, 30, 12, 18, 42, 128, 20, 2, 20]

private def vertices149 : Vector code149.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code149.extra 4))⟩]

private def edges149 : List (code149.Vertex × code149.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code149.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code149.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code149.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code149.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 291, 560, 821],
  [17, 288, 291, 561, 820],
  [17, 288, 291, 562, 819],
  [17, 288, 292, 560, 820],
  [17, 288, 292, 561, 819]
]

macro "mostafaReplayScoreK4From0145To0150" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code145 adj145 witness145 scaled145 2 vertices145 edges145 [17, 288, 291, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code146 adj146 witness146 scaled146 1 vertices146 edges146 [17, 288, 291, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code147 adj147 witness147 scaled147 2 vertices147 edges147 [17, 288, 291, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code148 adj148 witness148 scaled148 2 vertices148 edges148 [17, 288, 292, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code149 adj149 witness149 scaled149 4 vertices149 edges149 [17, 288, 292, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0145To0150

namespace ScoreK4From0150To0155

private def code150 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 5, 0, 3].get⟩

private def adj150 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 10, 12], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [4, 11]]

private def witness150 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled150 : Vector Nat 13 := #v[0, 22, 62, 78, 55, 22, 10, 6, 14, 26, 10, 1, 10]

private def vertices150 : Vector code150.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code150.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code150.extra 4))⟩]

private def edges150 : List (code150.Vertex × code150.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code150.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code150.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code150.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code150.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code150.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code150.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code150.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code150.extra 4))⟩, Sum.inl 3)]

private def code151 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 0, 6].get⟩

private def adj151 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 6], [2, 3], [3, 7, 12], [2, 3], [5, 8], [7, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness151 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled151 : Vector Nat 13 := #v[0, 22, 41, 71, 24, 78, 24, 30, 18, 6, 6, 18, 30]

private def vertices151 : Vector code151.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code151.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code151.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code151.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code151.extra 4))⟩]

private def edges151 : List (code151.Vertex × code151.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code151.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code151.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code151.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code151.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code151.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code151.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code151.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code151.extra 4))⟩, Sum.inl 3)]

private def code152 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 1, 5].get⟩

private def adj152 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [7, 8, 12], [2, 3], [3, 5], [5, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness152 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (7, 4), (5, 2), (6, 2), (3, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled152 : Vector Nat 13 := #v[0, 44, 82, 142, 48, 148, 48, 144, 50, 22, 8, 22, 50]

private def vertices152 : Vector code152.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code152.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code152.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code152.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code152.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code152.extra 4))⟩]

private def edges152 : List (code152.Vertex × code152.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code152.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code152.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code152.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code152.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code152.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code152.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code152.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code152.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code152.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code152.extra 4))⟩, Sum.inl 3)]

private def code153 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 2, 4].get⟩

private def adj153 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [8, 9, 12], [2, 3], [3, 8], [5, 7], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness153 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled153 : Vector Nat 13 := #v[0, 22, 41, 71, 24, 66, 24, 72, 70, 18, 2, 2, 18]

private def vertices153 : Vector code153.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code153.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code153.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code153.extra 4))⟩]

private def edges153 : List (code153.Vertex × code153.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code153.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code153.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code153.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code153.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code153.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code153.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code153.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code153.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code153.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code153.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code153.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code153.extra 4))⟩, Sum.inl 3)]

private def code154 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 3, 3].get⟩

private def adj154 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [9, 10, 12], [2, 3], [3, 8], [7, 9], [5, 8], [5, 11], [10, 12], [5, 11]]

private def witness154 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (8, 2), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (8, 4), (6, 2), (7, 2), (2, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled154 : Vector Nat 13 := #v[0, 44, 82, 142, 48, 110, 48, 144, 140, 128, 20, 2, 20]

private def vertices154 : Vector code154.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code154.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code154.extra 4))⟩]

private def edges154 : List (code154.Vertex × code154.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code154.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code154.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code154.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code154.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code154.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code154.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 293, 560, 819],
  [17, 289, 289, 560, 822],
  [17, 289, 289, 561, 821],
  [17, 289, 289, 562, 820],
  [17, 289, 289, 563, 819]
]

macro "mostafaReplayScoreK4From0150To0155" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code150 adj150 witness150 scaled150 2 vertices150 edges150 [17, 288, 293, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code151 adj151 witness151 scaled151 2 vertices151 edges151 [17, 289, 289, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code152 adj152 witness152 scaled152 4 vertices152 edges152 [17, 289, 289, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code153 adj153 witness153 scaled153 2 vertices153 edges153 [17, 289, 289, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code154 adj154 witness154 scaled154 4 vertices154 edges154 [17, 289, 289, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0150To0155

namespace ScoreK4From0155To0160

private def code155 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 0, 5].get⟩

private def adj155 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 8, 12], [2, 7], [3, 6], [5, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness155 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled155 : Vector Nat 13 := #v[0, 22, 42, 74, 42, 74, 6, 14, 25, 11, 4, 11, 25]

private def vertices155 : Vector code155.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code155.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code155.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code155.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code155.extra 4))⟩]

private def edges155 : List (code155.Vertex × code155.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code155.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code155.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code155.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code155.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code155.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code155.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code155.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code155.extra 4))⟩, Sum.inl 3)]

private def code156 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 1, 4].get⟩

private def adj156 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [8, 9, 12], [2, 7], [3, 6], [3, 5], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness156 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled156 : Vector Nat 13 := #v[0, 11, 21, 37, 21, 33, 3, 7, 35, 9, 1, 1, 9]

private def vertices156 : Vector code156.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code156.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code156.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code156.extra 4))⟩]

private def edges156 : List (code156.Vertex × code156.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code156.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code156.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code156.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code156.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code156.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code156.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code156.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code156.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code156.extra 4))⟩, Sum.inl 3)]

private def code157 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 2, 3].get⟩

private def adj157 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [9, 10, 12], [2, 7], [3, 6], [3, 9], [5, 8], [5, 11], [10, 12], [5, 11]]

private def witness157 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled157 : Vector Nat 13 := #v[0, 22, 42, 74, 42, 55, 6, 14, 70, 64, 10, 1, 10]

private def vertices157 : Vector code157.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code157.extra 4))⟩]

private def edges157 : List (code157.Vertex × code157.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code157.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code157.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code157.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code157.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code157.extra 4))⟩, Sum.inl 3)]

private def code158 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 0, 4].get⟩

private def adj158 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 9, 12], [2, 7], [6, 8], [3, 7], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness158 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled158 : Vector Nat 13 := #v[0, 22, 49, 76, 45, 66, 10, 11, 19, 18, 2, 2, 18]

private def vertices158 : Vector code158.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code158.extra 4))⟩]

private def edges158 : List (code158.Vertex × code158.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code158.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code158.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code158.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code158.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code158.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code158.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code158.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code158.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code158.extra 4))⟩, Sum.inl 3)]

private def code159 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 1, 3].get⟩

private def adj159 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [9, 10, 12], [2, 7], [6, 8], [3, 7], [3, 5], [5, 11], [10, 12], [5, 11]]

private def witness159 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled159 : Vector Nat 13 := #v[0, 44, 98, 152, 90, 110, 20, 22, 38, 128, 20, 2, 20]

private def vertices159 : Vector code159.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code159.extra 4))⟩]

private def edges159 : List (code159.Vertex × code159.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code159.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code159.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code159.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code159.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code159.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code159.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 289, 290, 560, 821],
  [17, 289, 290, 561, 820],
  [17, 289, 290, 562, 819],
  [17, 289, 291, 560, 820],
  [17, 289, 291, 561, 819]
]

macro "mostafaReplayScoreK4From0155To0160" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code155 adj155 witness155 scaled155 2 vertices155 edges155 [17, 289, 290, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code156 adj156 witness156 scaled156 1 vertices156 edges156 [17, 289, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code157 adj157 witness157 scaled157 2 vertices157 edges157 [17, 289, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code158 adj158 witness158 scaled158 2 vertices158 edges158 [17, 289, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code159 adj159 witness159 scaled159 4 vertices159 edges159 [17, 289, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0155To0160

namespace ScoreK4From0160To0165

private def code160 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 4, 0, 3].get⟩

private def adj160 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 10, 12], [2, 7], [6, 8], [7, 9], [3, 8], [5, 11], [10, 12], [5, 11]]

private def witness160 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled160 : Vector Nat 13 := #v[0, 22, 54, 74, 46, 55, 14, 10, 14, 22, 10, 1, 10]

private def vertices160 : Vector code160.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code160.extra 4))⟩]

private def edges160 : List (code160.Vertex × code160.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code160.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code160.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code160.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code160.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code160.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code160.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code160.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code160.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code160.extra 4))⟩, Sum.inl 3)]

private def code161 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 0, 4].get⟩

private def adj161 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 8], [2, 6], [3, 9, 12], [3, 4], [2, 8], [3, 7], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness161 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled161 : Vector Nat 13 := #v[0, 22, 44, 74, 25, 66, 31, 25, 31, 18, 2, 2, 18]

private def vertices161 : Vector code161.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code161.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code161.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code161.extra 4))⟩]

private def edges161 : List (code161.Vertex × code161.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code161.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code161.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code161.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code161.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code161.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code161.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code161.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code161.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code161.extra 4))⟩, Sum.inl 3)]

private def code162 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 1, 3].get⟩

private def adj162 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [6, 8, 9], [2, 6], [9, 10, 12], [3, 4], [2, 8], [3, 7], [3, 5], [5, 11], [10, 12], [5, 11]]

private def witness162 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (7, 4), (4, 2), (6, 2), (2, 2), (5, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled162 : Vector Nat 13 := #v[0, 44, 88, 148, 50, 110, 62, 50, 62, 128, 20, 2, 20]

private def vertices162 : Vector code162.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code162.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code162.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code162.extra 4))⟩]

private def edges162 : List (code162.Vertex × code162.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code162.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code162.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code162.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code162.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code162.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code162.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code162.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code162.extra 4))⟩, Sum.inl 3)]

private def code163 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 3, 0, 3].get⟩

private def adj163 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 10, 12], [3, 4], [2, 8], [7, 9], [3, 8], [5, 11], [10, 12], [5, 11]]

private def witness163 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled163 : Vector Nat 13 := #v[0, 22, 46, 70, 38, 55, 42, 14, 18, 22, 10, 1, 10]

private def vertices163 : Vector code163.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code163.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code163.extra 4))⟩]

private def edges163 : List (code163.Vertex × code163.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code163.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code163.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code163.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code163.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code163.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code163.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code163.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code163.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code163.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code163.extra 4))⟩, Sum.inl 3)]

private def code164 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 0, 5].get⟩

private def adj164 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 8, 12], [2, 7], [4, 6], [5, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness164 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (3, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled164 : Vector Nat 13 := #v[0, 44, 122, 80, 152, 148, 8, 14, 50, 22, 8, 22, 50]

private def vertices164 : Vector code164.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code164.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code164.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code164.extra 4))⟩]

private def edges164 : List (code164.Vertex × code164.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code164.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code164.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code164.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code164.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code164.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code164.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code164.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 289, 292, 560, 819],
  [17, 290, 290, 560, 820],
  [17, 290, 290, 561, 819],
  [17, 290, 291, 560, 819],
  [18, 288, 290, 560, 821]
]

macro "mostafaReplayScoreK4From0160To0165" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code160 adj160 witness160 scaled160 2 vertices160 edges160 [17, 289, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code161 adj161 witness161 scaled161 2 vertices161 edges161 [17, 290, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code162 adj162 witness162 scaled162 4 vertices162 edges162 [17, 290, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code163 adj163 witness163 scaled163 2 vertices163 edges163 [17, 290, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code164 adj164 witness164 scaled164 4 vertices164 edges164 [18, 288, 290, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0160To0165

namespace ScoreK4From0165To0170

private def code165 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 1, 4].get⟩

private def adj165 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [8, 9, 12], [2, 7], [4, 6], [4, 5], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness165 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled165 : Vector Nat 13 := #v[0, 22, 61, 40, 76, 66, 4, 7, 70, 18, 2, 2, 18]

private def vertices165 : Vector code165.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code165.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code165.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code165.extra 4))⟩]

private def edges165 : List (code165.Vertex × code165.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code165.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code165.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code165.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code165.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code165.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code165.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code165.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code165.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code165.extra 4))⟩, Sum.inl 3)]

private def code166 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 2, 3].get⟩

private def adj166 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [9, 10, 12], [2, 7], [4, 6], [4, 9], [5, 8], [5, 11], [10, 12], [5, 11]]

private def witness166 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (2, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled166 : Vector Nat 13 := #v[0, 44, 122, 80, 152, 110, 8, 14, 140, 128, 20, 2, 20]

private def vertices166 : Vector code166.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code166.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code166.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code166.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code166.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code166.extra 4))⟩]

private def edges166 : List (code166.Vertex × code166.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code166.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code166.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code166.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code166.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code166.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code166.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code166.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code166.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code166.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code166.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code166.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code166.extra 4))⟩, Sum.inl 3)]

private def code167 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 0, 4].get⟩

private def adj167 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 9, 12], [2, 7], [6, 8], [4, 7], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness167 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled167 : Vector Nat 13 := #v[0, 11, 33, 20, 39, 33, 4, 1, 6, 9, 1, 1, 9]

private def vertices167 : Vector code167.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code167.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code167.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code167.extra 4))⟩]

private def edges167 : List (code167.Vertex × code167.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code167.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code167.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code167.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code167.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code167.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code167.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code167.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code167.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code167.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code167.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code167.extra 4))⟩, Sum.inl 3)]

private def code168 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 1, 3].get⟩

private def adj168 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [9, 10, 12], [2, 7], [6, 8], [4, 7], [4, 5], [5, 11], [10, 12], [5, 11]]

private def witness168 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled168 : Vector Nat 13 := #v[0, 22, 66, 40, 78, 55, 8, 2, 12, 64, 10, 1, 10]

private def vertices168 : Vector code168.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code168.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code168.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code168.extra 4))⟩]

private def edges168 : List (code168.Vertex × code168.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code168.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code168.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code168.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code168.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code168.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code168.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code168.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code168.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code168.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code168.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code168.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code168.extra 4))⟩, Sum.inl 3)]

private def code169 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 4, 0, 3].get⟩

private def adj169 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 10, 12], [2, 7], [6, 8], [7, 9], [4, 8], [5, 11], [10, 12], [5, 11]]

private def witness169 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled169 : Vector Nat 13 := #v[0, 44, 140, 80, 154, 110, 34, 14, 16, 38, 20, 2, 20]

private def vertices169 : Vector code169.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code169.extra 4))⟩]

private def edges169 : List (code169.Vertex × code169.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code169.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code169.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code169.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code169.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code169.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code169.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code169.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code169.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code169.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code169.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 288, 290, 561, 820],
  [18, 288, 290, 562, 819],
  [18, 288, 291, 560, 820],
  [18, 288, 291, 561, 819],
  [18, 288, 292, 560, 819]
]

macro "mostafaReplayScoreK4From0165To0170" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code165 adj165 witness165 scaled165 2 vertices165 edges165 [18, 288, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code166 adj166 witness166 scaled166 4 vertices166 edges166 [18, 288, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code167 adj167 witness167 scaled167 1 vertices167 edges167 [18, 288, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code168 adj168 witness168 scaled168 2 vertices168 edges168 [18, 288, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code169 adj169 witness169 scaled169 4 vertices169 edges169 [18, 288, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0165To0170

namespace ScoreK4From0170To0175

private def code170 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 0, 5].get⟩

private def adj170 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 7], [2, 4], [4, 8, 12], [2, 4], [6, 9], [8, 10], [9, 11], [10, 12], [6, 11]]

private def witness170 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 2), (4, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (6, 4), (7, 4), (4, 2), (5, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled170 : Vector Nat 13 := #v[0, 44, 110, 80, 146, 56, 148, 56, 50, 22, 8, 22, 50]

private def vertices170 : Vector code170.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code170.extra 4))⟩]

private def edges170 : List (code170.Vertex × code170.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code170.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code170.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code170.extra 4))⟩, Sum.inl 3)]

private def code171 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 1, 4].get⟩

private def adj171 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [8, 9, 12], [2, 4], [4, 6], [6, 10], [9, 11], [10, 12], [6, 11]]

private def witness171 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (7, 2), (4, 1), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled171 : Vector Nat 13 := #v[0, 22, 55, 40, 73, 28, 66, 28, 70, 18, 2, 2, 18]

private def vertices171 : Vector code171.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code171.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code171.extra 4))⟩]

private def edges171 : List (code171.Vertex × code171.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code171.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code171.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code171.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code171.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code171.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code171.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code171.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code171.extra 4))⟩, Sum.inl 3)]

private def code172 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 2, 3].get⟩

private def adj172 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [9, 10, 12], [2, 4], [4, 9], [6, 8], [6, 11], [10, 12], [6, 11]]

private def witness172 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (8, 2), (4, 1), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (7, 4), (8, 4), (5, 2), (6, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled172 : Vector Nat 13 := #v[0, 44, 110, 80, 146, 56, 110, 56, 140, 128, 20, 2, 20]

private def vertices172 : Vector code172.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code172.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code172.extra 4))⟩]

private def edges172 : List (code172.Vertex × code172.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code172.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code172.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code172.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code172.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code172.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code172.extra 4))⟩, Sum.inl 3)]

private def code173 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 0, 4].get⟩

private def adj173 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 9, 12], [2, 8], [4, 7], [6, 10], [9, 11], [10, 12], [6, 11]]

private def witness173 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled173 : Vector Nat 13 := #v[0, 11, 28, 20, 36, 24, 33, 4, 6, 9, 1, 1, 9]

private def vertices173 : Vector code173.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code173.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code173.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code173.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code173.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code173.extra 4))⟩]

private def edges173 : List (code173.Vertex × code173.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code173.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code173.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code173.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code173.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code173.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code173.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code173.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code173.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code173.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code173.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code173.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code173.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code173.extra 4))⟩, Sum.inl 3)]

private def code174 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 1, 3].get⟩

private def adj174 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [9, 10, 12], [2, 8], [4, 7], [4, 6], [6, 11], [10, 12], [6, 11]]

private def witness174 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 2), (5, 2), (2, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled174 : Vector Nat 13 := #v[0, 22, 56, 40, 72, 48, 55, 8, 12, 64, 10, 1, 10]

private def vertices174 : Vector code174.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code174.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code174.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code174.extra 4))⟩]

private def edges174 : List (code174.Vertex × code174.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code174.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code174.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code174.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code174.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code174.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code174.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code174.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code174.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code174.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 289, 289, 560, 821],
  [18, 289, 289, 561, 820],
  [18, 289, 289, 562, 819],
  [18, 289, 290, 560, 820],
  [18, 289, 290, 561, 819]
]

macro "mostafaReplayScoreK4From0170To0175" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code170 adj170 witness170 scaled170 4 vertices170 edges170 [18, 289, 289, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code171 adj171 witness171 scaled171 2 vertices171 edges171 [18, 289, 289, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code172 adj172 witness172 scaled172 4 vertices172 edges172 [18, 289, 289, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code173 adj173 witness173 scaled173 1 vertices173 edges173 [18, 289, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code174 adj174 witness174 scaled174 2 vertices174 edges174 [18, 289, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0170To0175
