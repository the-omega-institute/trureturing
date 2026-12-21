/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0070To0075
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
