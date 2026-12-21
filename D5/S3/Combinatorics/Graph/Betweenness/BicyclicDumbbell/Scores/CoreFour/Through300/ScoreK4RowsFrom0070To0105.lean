/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4RowsFrom0070To0105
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

namespace ScoreK4From0070To0075

private def code70 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 0, 4].get⟩

private def adj70 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [4, 5, 7], [1, 5], [2, 8, 11], [2, 3], [1, 7], [2, 6], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness70 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled70 : Vector Nat 12 := #v[0, 24, 64, 17, 58, 25, 17, 25, 16, 2, 2, 16]

private def vertices70 : Vector code70.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code70.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code70.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code70.extra 4))⟩]

private def edges70 : List (code70.Vertex × code70.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code70.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code70.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code70.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code70.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code70.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code70.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code70.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code70.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code70.extra 4))⟩, Sum.inl 3)]

private def code71 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 1, 3].get⟩

private def adj71 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [8, 9, 11], [2, 3], [1, 7], [2, 6], [2, 4], [4, 10], [9, 11], [4, 10]]

private def witness71 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (4, 2), (6, 2), (2, 2), (5, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled71 : Vector Nat 12 := #v[0, 48, 128, 34, 98, 50, 34, 50, 112, 18, 2, 18]

private def vertices71 : Vector code71.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code71.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code71.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code71.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code71.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code71.extra 4))⟩]

private def edges71 : List (code71.Vertex × code71.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code71.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code71.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code71.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code71.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code71.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code71.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code71.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code71.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code71.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code71.extra 4))⟩, Sum.inl 3)]

private def code72 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 0, 3].get⟩

private def adj72 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 9, 11], [2, 3], [1, 7], [6, 8], [2, 7], [4, 10], [9, 11], [4, 10]]

private def witness72 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled72 : Vector Nat 12 := #v[0, 26, 62, 26, 49, 32, 10, 16, 22, 9, 1, 9]

private def vertices72 : Vector code72.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code72.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code72.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code72.extra 4))⟩]

private def edges72 : List (code72.Vertex × code72.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code72.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code72.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code72.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code72.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code72.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code72.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code72.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code72.extra 4))⟩, Sum.inl 3)]

private def code73 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 0, 6].get⟩

private def adj73 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 5], [3, 6, 11], [2, 3], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness73 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled73 : Vector Nat 12 := #v[0, 10, 18, 28, 33, 0, 13, 8, 3, 3, 8, 13]

private def vertices73 : Vector code73.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code73.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code73.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code73.extra 4))⟩]

private def edges73 : List (code73.Vertex × code73.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code73.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code73.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code73.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code73.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inl 3)]

private def code74 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 1, 5].get⟩

private def adj74 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [6, 7, 11], [2, 3], [3, 4], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness74 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (3, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled74 : Vector Nat 12 := #v[0, 20, 36, 56, 64, 0, 60, 22, 10, 4, 10, 22]

private def vertices74 : Vector code74.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code74.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code74.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code74.extra 4))⟩]

private def edges74 : List (code74.Vertex × code74.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code74.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code74.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code74.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code74.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code74.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code74.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code74.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code74.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code74.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code74.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 290, 290, 560, 820],
  [16, 290, 290, 561, 819],
  [16, 290, 291, 560, 819],
  [17, 288, 289, 560, 822],
  [17, 288, 289, 561, 821]
]

macro "mostafaReplayScoreK4From0070To0075" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code70 adj70 witness70 scaled70 2 vertices70 edges70 [16, 290, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code71 adj71 witness71 scaled71 4 vertices71 edges71 [16, 290, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code72 adj72 witness72 scaled72 2 vertices72 edges72 [16, 290, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code73 adj73 witness73 scaled73 1 vertices73 edges73 [17, 288, 289, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code74 adj74 witness74 scaled74 2 vertices74 edges74 [17, 288, 289, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0070To0075

namespace ScoreK4From0075To0080

private def code75 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 2, 4].get⟩

private def adj75 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [7, 8, 11], [2, 3], [3, 7], [4, 6], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness75 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled75 : Vector Nat 12 := #v[0, 10, 18, 28, 29, 0, 30, 30, 8, 1, 1, 8]

private def vertices75 : Vector code75.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code75.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code75.extra 4))⟩]

private def edges75 : List (code75.Vertex × code75.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code75.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code75.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code75.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inl 3)]

private def code76 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 3, 3].get⟩

private def adj76 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [8, 9, 11], [2, 3], [3, 7], [6, 8], [4, 7], [4, 10], [9, 11], [4, 10]]

private def witness76 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (6, 2), (2, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled76 : Vector Nat 12 := #v[0, 20, 36, 56, 49, 0, 60, 60, 56, 9, 1, 9]

private def vertices76 : Vector code76.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code76.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code76.extra 4))⟩]

private def edges76 : List (code76.Vertex × code76.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code76.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code76.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code76.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code76.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code76.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code76.extra 4))⟩, Sum.inl 3)]

private def code77 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 0, 5].get⟩

private def adj77 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 7, 11], [2, 6], [3, 5], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness77 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled77 : Vector Nat 12 := #v[0, 40, 86, 126, 128, 6, 14, 44, 20, 8, 20, 44]

private def vertices77 : Vector code77.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code77.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code77.extra 4))⟩]

private def edges77 : List (code77.Vertex × code77.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code77.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code77.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code77.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inl 3)]

private def code78 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 1, 4].get⟩

private def adj78 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [7, 8, 11], [2, 6], [3, 5], [3, 4], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness78 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled78 : Vector Nat 12 := #v[0, 20, 43, 63, 58, 3, 7, 60, 16, 2, 2, 16]

private def vertices78 : Vector code78.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code78.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code78.extra 4))⟩]

private def edges78 : List (code78.Vertex × code78.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code78.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code78.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code78.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code78.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code78.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code78.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code78.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code78.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code78.extra 4))⟩, Sum.inl 3)]

private def code79 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 2, 3].get⟩

private def adj79 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [8, 9, 11], [2, 6], [3, 5], [3, 8], [4, 7], [4, 10], [9, 11], [4, 10]]

private def witness79 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (2, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled79 : Vector Nat 12 := #v[0, 40, 86, 126, 98, 6, 14, 120, 112, 18, 2, 18]

private def vertices79 : Vector code79.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code79.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code79.extra 4))⟩]

private def edges79 : List (code79.Vertex × code79.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code79.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code79.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code79.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code79.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code79.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code79.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 289, 562, 820],
  [17, 288, 289, 563, 819],
  [17, 288, 290, 560, 821],
  [17, 288, 290, 561, 820],
  [17, 288, 290, 562, 819]
]

macro "mostafaReplayScoreK4From0075To0080" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code75 adj75 witness75 scaled75 1 vertices75 edges75 [17, 288, 289, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code76 adj76 witness76 scaled76 2 vertices76 edges76 [17, 288, 289, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code77 adj77 witness77 scaled77 4 vertices77 edges77 [17, 288, 290, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code78 adj78 witness78 scaled78 2 vertices78 edges78 [17, 288, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code79 adj79 witness79 scaled79 4 vertices79 edges79 [17, 288, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0075To0080

namespace ScoreK4From0080To0085

private def code80 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 0, 4].get⟩

private def adj80 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 8, 11], [2, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness80 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled80 : Vector Nat 12 := #v[0, 10, 24, 33, 29, 3, 1, 6, 8, 1, 1, 8]

private def vertices80 : Vector code80.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code80.extra 4))⟩]

private def edges80 : List (code80.Vertex × code80.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code80.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code80.extra 4))⟩, Sum.inl 3)]

private def code81 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 1, 3].get⟩

private def adj81 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [8, 9, 11], [2, 6], [5, 7], [3, 6], [3, 4], [4, 10], [9, 11], [4, 10]]

private def witness81 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled81 : Vector Nat 12 := #v[0, 20, 48, 66, 49, 6, 2, 12, 56, 9, 1, 9]

private def vertices81 : Vector code81.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code81.extra 4))⟩]

private def edges81 : List (code81.Vertex × code81.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code81.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code81.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inl 3)]

private def code82 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 0, 3].get⟩

private def adj82 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 9, 11], [2, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [4, 10]]

private def witness82 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled82 : Vector Nat 12 := #v[0, 40, 104, 132, 98, 28, 12, 16, 36, 18, 2, 18]

private def vertices82 : Vector code82.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code82.extra 4))⟩]

private def edges82 : List (code82.Vertex × code82.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code82.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code82.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code82.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inl 3)]

private def code83 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 0, 5].get⟩

private def adj83 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 6], [2, 3], [3, 7, 11], [2, 3], [5, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness83 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 4), (7, 4), (6, 4), (4, 2), (5, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled83 : Vector Nat 12 := #v[0, 40, 74, 122, 42, 128, 42, 44, 20, 8, 20, 44]

private def vertices83 : Vector code83.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code83.extra 4))⟩]

private def edges83 : List (code83.Vertex × code83.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code83.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code83.extra 4))⟩, Sum.inl 3)]

private def code84 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 1, 4].get⟩

private def adj84 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [7, 8, 11], [2, 3], [3, 5], [5, 9], [8, 10], [9, 11], [5, 10]]

private def witness84 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled84 : Vector Nat 12 := #v[0, 20, 37, 61, 21, 58, 21, 60, 16, 2, 2, 16]

private def vertices84 : Vector code84.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code84.extra 4))⟩]

private def edges84 : List (code84.Vertex × code84.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 291, 560, 820],
  [17, 288, 291, 561, 819],
  [17, 288, 292, 560, 819],
  [17, 289, 289, 560, 821],
  [17, 289, 289, 561, 820]
]

macro "mostafaReplayScoreK4From0080To0085" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code80 adj80 witness80 scaled80 1 vertices80 edges80 [17, 288, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code81 adj81 witness81 scaled81 2 vertices81 edges81 [17, 288, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code82 adj82 witness82 scaled82 4 vertices82 edges82 [17, 288, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code83 adj83 witness83 scaled83 4 vertices83 edges83 [17, 289, 289, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code84 adj84 witness84 scaled84 2 vertices84 edges84 [17, 289, 289, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0080To0085

namespace ScoreK4From0085To0090

private def code85 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 2, 3].get⟩

private def adj85 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [8, 9, 11], [2, 3], [3, 8], [5, 7], [5, 10], [9, 11], [5, 10]]

private def witness85 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (7, 4), (5, 2), (6, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled85 : Vector Nat 12 := #v[0, 40, 74, 122, 42, 98, 42, 120, 112, 18, 2, 18]

private def vertices85 : Vector code85.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code85.extra 4))⟩]

private def edges85 : List (code85.Vertex × code85.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code85.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code85.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code85.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code85.extra 4))⟩, Sum.inl 3)]

private def code86 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 0, 4].get⟩

private def adj86 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 8, 11], [2, 7], [3, 6], [5, 9], [8, 10], [9, 11], [5, 10]]

private def witness86 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled86 : Vector Nat 12 := #v[0, 10, 19, 31, 18, 29, 3, 6, 8, 1, 1, 8]

private def vertices86 : Vector code86.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code86.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code86.extra 4))⟩]

private def edges86 : List (code86.Vertex × code86.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code86.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code86.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inl 3)]

private def code87 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 1, 3].get⟩

private def adj87 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [8, 9, 11], [2, 7], [3, 6], [3, 5], [5, 10], [9, 11], [5, 10]]

private def witness87 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled87 : Vector Nat 12 := #v[0, 20, 38, 62, 36, 49, 6, 12, 56, 9, 1, 9]

private def vertices87 : Vector code87.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code87.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code87.extra 4))⟩]

private def edges87 : List (code87.Vertex × code87.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code87.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code87.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code87.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code87.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code87.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code87.extra 4))⟩, Sum.inl 3)]

private def code88 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 0, 3].get⟩

private def adj88 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 9, 11], [2, 7], [6, 8], [3, 7], [5, 10], [9, 11], [5, 10]]

private def witness88 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled88 : Vector Nat 12 := #v[0, 40, 88, 124, 76, 98, 20, 20, 32, 18, 2, 18]

private def vertices88 : Vector code88.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code88.extra 4))⟩]

private def edges88 : List (code88.Vertex × code88.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code88.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code88.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code88.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code88.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code88.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inl 3)]

private def code89 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 2, 2, 0, 3].get⟩

private def adj89 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 8], [2, 6], [3, 9, 11], [3, 4], [2, 8], [3, 7], [5, 10], [9, 11], [5, 10]]

private def witness89 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (6, 4), (3, 2), (5, 2), (2, 2), (4, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled89 : Vector Nat 12 := #v[0, 40, 80, 120, 44, 98, 52, 44, 52, 18, 2, 18]

private def vertices89 : Vector code89.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code89.extra 4))⟩]

private def edges89 : List (code89.Vertex × code89.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code89.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code89.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code89.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code89.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code89.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 289, 289, 562, 819],
  [17, 289, 290, 560, 820],
  [17, 289, 290, 561, 819],
  [17, 289, 291, 560, 819],
  [17, 290, 290, 560, 819]
]

macro "mostafaReplayScoreK4From0085To0090" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code85 adj85 witness85 scaled85 4 vertices85 edges85 [17, 289, 289, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code86 adj86 witness86 scaled86 1 vertices86 edges86 [17, 289, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code87 adj87 witness87 scaled87 2 vertices87 edges87 [17, 289, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code88 adj88 witness88 scaled88 4 vertices88 edges88 [17, 289, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code89 adj89 witness89 scaled89 4 vertices89 edges89 [17, 290, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0085To0090

namespace ScoreK4From0090To0095

private def code90 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 0, 5].get⟩

private def adj90 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 6], [4, 7, 11], [2, 4], [5, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness90 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled90 : Vector Nat 12 := #v[0, 20, 48, 36, 60, 64, 0, 22, 10, 4, 10, 22]

private def vertices90 : Vector code90.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code90.extra 4))⟩]

private def edges90 : List (code90.Vertex × code90.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code90.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inl 3)]

private def code91 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 1, 4].get⟩

private def adj91 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 6, 7], [7, 8, 11], [2, 4], [4, 5], [5, 9], [8, 10], [9, 11], [5, 10]]

private def witness91 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled91 : Vector Nat 12 := #v[0, 10, 24, 18, 30, 29, 0, 30, 8, 1, 1, 8]

private def vertices91 : Vector code91.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code91.extra 4))⟩]

private def edges91 : List (code91.Vertex × code91.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code91.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inl 3)]

private def code92 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 2, 3].get⟩

private def adj92 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 6, 7], [8, 9, 11], [2, 4], [4, 8], [5, 7], [5, 10], [9, 11], [5, 10]]

private def witness92 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled92 : Vector Nat 12 := #v[0, 20, 48, 36, 60, 49, 0, 60, 56, 9, 1, 9]

private def vertices92 : Vector code92.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code92.extra 4))⟩]

private def edges92 : List (code92.Vertex × code92.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code92.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code92.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inl 3)]

private def code93 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 0, 4].get⟩

private def adj93 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 8, 11], [2, 7], [4, 6], [5, 9], [8, 10], [9, 11], [5, 10]]

private def witness93 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled93 : Vector Nat 12 := #v[0, 20, 54, 36, 64, 58, 4, 6, 16, 2, 2, 16]

private def vertices93 : Vector code93.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code93.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code93.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code93.extra 4))⟩]

private def edges93 : List (code93.Vertex × code93.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code93.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code93.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code93.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code93.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code93.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inl 3)]

private def code94 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 1, 3].get⟩

private def adj94 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [8, 9, 11], [2, 7], [4, 6], [4, 5], [5, 10], [9, 11], [5, 10]]

private def witness94 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 2), (6, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled94 : Vector Nat 12 := #v[0, 40, 108, 72, 128, 98, 8, 12, 112, 18, 2, 18]

private def vertices94 : Vector code94.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code94.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code94.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code94.extra 4))⟩]

private def edges94 : List (code94.Vertex × code94.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code94.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code94.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code94.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code94.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code94.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code94.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code94.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 288, 289, 560, 821],
  [18, 288, 289, 561, 820],
  [18, 288, 289, 562, 819],
  [18, 288, 290, 560, 820],
  [18, 288, 290, 561, 819]
]

macro "mostafaReplayScoreK4From0090To0095" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code90 adj90 witness90 scaled90 2 vertices90 edges90 [18, 288, 289, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code91 adj91 witness91 scaled91 1 vertices91 edges91 [18, 288, 289, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code92 adj92 witness92 scaled92 2 vertices92 edges92 [18, 288, 289, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code93 adj93 witness93 scaled93 2 vertices93 edges93 [18, 288, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code94 adj94 witness94 scaled94 4 vertices94 edges94 [18, 288, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0090To0095

namespace ScoreK4From0095To0100

private def code95 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 0, 3].get⟩

private def adj95 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 9, 11], [2, 7], [6, 8], [4, 7], [5, 10], [9, 11], [5, 10]]

private def witness95 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled95 : Vector Nat 12 := #v[0, 20, 58, 36, 64, 49, 8, 2, 10, 9, 1, 9]

private def vertices95 : Vector code95.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code95.extra 4))⟩]

private def edges95 : List (code95.Vertex × code95.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code95.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code95.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code95.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code95.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code95.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code95.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code95.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inl 3)]

private def code96 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 0, 4].get⟩

private def adj96 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 7], [2, 4], [4, 8, 11], [2, 4], [6, 9], [8, 10], [9, 11], [6, 10]]

private def witness96 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 2), (4, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled96 : Vector Nat 12 := #v[0, 20, 49, 36, 61, 24, 58, 24, 16, 2, 2, 16]

private def vertices96 : Vector code96.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code96.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code96.extra 4))⟩]

private def edges96 : List (code96.Vertex × code96.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code96.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code96.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code96.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inl 3)]

private def code97 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 1, 3].get⟩

private def adj97 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [8, 9, 11], [2, 4], [4, 6], [6, 10], [9, 11], [6, 10]]

private def witness97 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (7, 2), (4, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (6, 4), (7, 4), (4, 2), (5, 2), (2, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled97 : Vector Nat 12 := #v[0, 40, 98, 72, 122, 48, 98, 48, 112, 18, 2, 18]

private def vertices97 : Vector code97.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code97.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code97.extra 4))⟩]

private def edges97 : List (code97.Vertex × code97.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code97.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code97.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code97.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code97.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code97.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code97.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inl 3)]

private def code98 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 0, 3].get⟩

private def adj98 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 9, 11], [2, 8], [4, 7], [6, 10], [9, 11], [6, 10]]

private def witness98 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (4, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled98 : Vector Nat 12 := #v[0, 20, 50, 36, 58, 40, 49, 8, 10, 9, 1, 9]

private def vertices98 : Vector code98.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code98.extra 4))⟩]

private def edges98 : List (code98.Vertex × code98.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code98.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code98.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code98.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code98.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inl 3)]

private def code99 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 1, 0, 4].get⟩

private def adj99 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 7], [4, 8, 11], [2, 3], [2, 4], [5, 9], [8, 10], [9, 11], [5, 10]]

private def witness99 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled99 : Vector Nat 12 := #v[0, 10, 28, 18, 30, 29, 24, 0, 8, 1, 1, 8]

private def vertices99 : Vector code99.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code99.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code99.extra 4))⟩]

private def edges99 : List (code99.Vertex × code99.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code99.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code99.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code99.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code99.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code99.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code99.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code99.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code99.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 288, 291, 560, 819],
  [18, 289, 289, 560, 820],
  [18, 289, 289, 561, 819],
  [18, 289, 290, 560, 819],
  [19, 288, 289, 560, 820]
]

macro "mostafaReplayScoreK4From0095To0100" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code95 adj95 witness95 scaled95 2 vertices95 edges95 [18, 288, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code96 adj96 witness96 scaled96 2 vertices96 edges96 [18, 289, 289, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code97 adj97 witness97 scaled97 4 vertices97 edges97 [18, 289, 289, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code98 adj98 witness98 scaled98 2 vertices98 edges98 [18, 289, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code99 adj99 witness99 scaled99 1 vertices99 edges99 [19, 288, 289, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0095To0100

namespace ScoreK4From0100To0105

private def code100 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 1, 1, 3].get⟩

private def adj100 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 7, 8], [8, 9, 11], [2, 3], [2, 4], [4, 5], [5, 10], [9, 11], [5, 10]]

private def witness100 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 2), (2, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled100 : Vector Nat 12 := #v[0, 20, 56, 36, 60, 49, 48, 0, 56, 9, 1, 9]

private def vertices100 : Vector code100.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code100.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code100.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code100.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code100.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code100.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code100.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code100.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code100.extra 4))⟩]

private def edges100 : List (code100.Vertex × code100.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code100.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code100.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code100.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code100.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code100.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code100.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code100.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code100.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code100.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code100.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code100.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code100.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code100.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code100.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code100.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code100.extra 4))⟩, Sum.inl 3)]

private def code101 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 0, 3].get⟩

private def adj101 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 9, 11], [2, 3], [2, 8], [4, 7], [5, 10], [9, 11], [5, 10]]

private def witness101 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 2), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (3, 2), (2, 1), (0, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (2, 2), (5, 2), (5, 4), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled101 : Vector Nat 12 := #v[0, 40, 122, 72, 122, 98, 96, 10, 10, 18, 2, 18]

private def vertices101 : Vector code101.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code101.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code101.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code101.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code101.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code101.extra 4))⟩]

private def edges101 : List (code101.Vertex × code101.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code101.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code101.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code101.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code101.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code101.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code101.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code101.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code101.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code101.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code101.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code101.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code101.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code101.extra 4))⟩, Sum.inl 3)]

private def code102 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 0, 3].get⟩

private def adj102 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 8], [2, 4], [4, 9, 11], [2, 3], [2, 4], [6, 10], [9, 11], [6, 10]]

private def witness102 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (7, 2), (3, 1), (5, 1), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (6, 2), (2, 1), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (5, 2), (1, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (5, 4), (7, 4), (3, 2), (4, 2), (2, 2), (6, 4), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled102 : Vector Nat 12 := #v[0, 40, 114, 72, 114, 50, 98, 96, 50, 18, 2, 18]

private def vertices102 : Vector code102.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code102.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code102.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code102.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code102.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code102.extra 4))⟩]

private def edges102 : List (code102.Vertex × code102.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code102.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code102.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code102.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code102.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code102.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code102.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code102.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code102.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code102.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code102.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code102.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code102.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code102.extra 4))⟩, Sum.inl 3)]

private def code103 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 0, 1, 0, 3].get⟩

private def adj103 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 5, 7], [4, 9, 11], [3, 8], [2, 4], [2, 6], [5, 10], [9, 11], [5, 10]]

private def witness103 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled103 : Vector Nat 12 := #v[0, 20, 60, 36, 56, 49, 48, 0, 56, 9, 1, 9]

private def vertices103 : Vector code103.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code103.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code103.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code103.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code103.extra 4))⟩]

private def edges103 : List (code103.Vertex × code103.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code103.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code103.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code103.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code103.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code103.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code103.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code103.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code103.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code103.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code103.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code103.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code103.extra 4))⟩, Sum.inl 3)]

private def code104 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 0, 7].get⟩

private def adj104 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 6, 12], [1, 5], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness104 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (7, 4), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled104 : Vector Nat 13 := #v[0, 62, 132, 158, 4, 18, 68, 48, 28, 18, 28, 48, 68]

private def vertices104 : Vector code104.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code104.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code104.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code104.extra 4))⟩]

private def edges104 : List (code104.Vertex × code104.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code104.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code104.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code104.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code104.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code104.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code104.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code104.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code104.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code104.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code104.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [19, 288, 289, 561, 819],
  [19, 288, 290, 560, 819],
  [19, 289, 289, 560, 819],
  [20, 288, 289, 560, 819],
  [16, 288, 290, 560, 823]
]

macro "mostafaReplayScoreK4From0100To0105" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code100 adj100 witness100 scaled100 2 vertices100 edges100 [19, 288, 289, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code101 adj101 witness101 scaled101 4 vertices101 edges101 [19, 288, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code102 adj102 witness102 scaled102 4 vertices102 edges102 [19, 289, 289, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code103 adj103 witness103 scaled103 2 vertices103 edges103 [20, 288, 289, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code104 adj104 witness104 scaled104 4 vertices104 edges104 [16, 288, 290, 560, 823]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0100To0105
