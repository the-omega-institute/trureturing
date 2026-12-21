/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0140To0145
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
