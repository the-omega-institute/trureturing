/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4RowsFrom0105To0140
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

namespace ScoreK4From0105To0110

private def code105 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 1, 6].get⟩

private def adj105 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 6], [6, 7, 12], [1, 5], [2, 4], [2, 3], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness105 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled105 : Vector Nat 13 := #v[0, 31, 66, 78, 2, 9, 70, 30, 18, 6, 6, 18, 30]

private def vertices105 : Vector code105.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code105.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code105.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code105.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code105.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code105.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code105.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code105.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code105.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code105.extra 4))⟩]

private def edges105 : List (code105.Vertex × code105.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code105.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code105.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code105.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code105.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code105.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code105.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code105.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code105.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code105.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code105.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code105.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code105.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code105.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code105.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code105.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code105.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code105.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code105.extra 4))⟩, Sum.inl 3)]

private def code106 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 2, 5].get⟩

private def adj106 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 6], [7, 8, 12], [1, 5], [2, 4], [2, 7], [3, 6], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness106 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (8, 4), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled106 : Vector Nat 13 := #v[0, 62, 132, 148, 4, 18, 140, 144, 50, 22, 8, 22, 50]

private def vertices106 : Vector code106.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code106.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code106.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code106.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code106.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code106.extra 4))⟩]

private def edges106 : List (code106.Vertex × code106.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code106.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code106.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code106.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code106.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code106.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code106.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code106.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code106.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code106.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code106.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code106.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code106.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code106.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inl 3)]

private def code107 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 3, 4].get⟩

private def adj107 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 6], [8, 9, 12], [1, 5], [2, 4], [2, 7], [6, 8], [3, 7], [3, 10], [9, 11], [10, 12], [3, 11]]

private def witness107 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 2), (2, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled107 : Vector Nat 13 := #v[0, 31, 66, 66, 2, 9, 70, 72, 70, 18, 2, 2, 18]

private def vertices107 : Vector code107.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code107.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code107.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code107.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code107.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code107.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code107.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code107.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code107.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code107.extra 4))⟩]

private def edges107 : List (code107.Vertex × code107.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code107.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code107.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code107.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code107.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code107.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code107.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code107.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code107.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code107.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code107.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code107.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code107.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code107.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code107.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code107.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code107.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code107.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code107.extra 4))⟩, Sum.inl 3)]

private def code108 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 4, 3].get⟩

private def adj108 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 6], [9, 10, 12], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [3, 8], [3, 11], [10, 12], [3, 11]]

private def witness108 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (0, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (7, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(3, 2), (2, 2), (1, 1), (6, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (2, 2), (9, 4), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled108 : Vector Nat 13 := #v[0, 62, 132, 110, 4, 18, 140, 144, 140, 128, 20, 2, 20]

private def vertices108 : Vector code108.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code108.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code108.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code108.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code108.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code108.extra 4))⟩]

private def edges108 : List (code108.Vertex × code108.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code108.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code108.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code108.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code108.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code108.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code108.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code108.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code108.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code108.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code108.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code108.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code108.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code108.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code108.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code108.extra 4))⟩, Sum.inl 3)]

private def code109 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 0, 6].get⟩

private def adj109 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 7, 12], [1, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness109 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled109 : Vector Nat 13 := #v[0, 19, 37, 39, 2, 1, 8, 15, 9, 3, 3, 9, 15]

private def vertices109 : Vector code109.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code109.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code109.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code109.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code109.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code109.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code109.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code109.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code109.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code109.extra 4))⟩]

private def edges109 : List (code109.Vertex × code109.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code109.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code109.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code109.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code109.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code109.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code109.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code109.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code109.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code109.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code109.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code109.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code109.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code109.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code109.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code109.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code109.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code109.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code109.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 290, 561, 822],
  [16, 288, 290, 562, 821],
  [16, 288, 290, 563, 820],
  [16, 288, 290, 564, 819],
  [16, 288, 291, 560, 822]
]

macro "mostafaReplayScoreK4From0105To0110" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code105 adj105 witness105 scaled105 2 vertices105 edges105 [16, 288, 290, 561, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code106 adj106 witness106 scaled106 4 vertices106 edges106 [16, 288, 290, 562, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code107 adj107 witness107 scaled107 2 vertices107 edges107 [16, 288, 290, 563, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code108 adj108 witness108 scaled108 4 vertices108 edges108 [16, 288, 290, 564, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code109 adj109 witness109 scaled109 1 vertices109 edges109 [16, 288, 291, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0105To0110

namespace ScoreK4From0110To0115

private def code110 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 1, 5].get⟩

private def adj110 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 7], [7, 8, 12], [1, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness110 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (7, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled110 : Vector Nat 13 := #v[0, 38, 74, 74, 4, 2, 16, 72, 25, 11, 4, 11, 25]

private def vertices110 : Vector code110.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code110.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code110.extra 4))⟩]

private def edges110 : List (code110.Vertex × code110.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code110.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code110.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code110.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code110.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code110.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code110.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inl 3)]

private def code111 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 2, 4].get⟩

private def adj111 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 7], [8, 9, 12], [1, 5], [4, 6], [2, 5], [2, 8], [3, 7], [3, 10], [9, 11], [10, 12], [3, 11]]

private def witness111 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled111 : Vector Nat 13 := #v[0, 19, 37, 33, 2, 1, 8, 36, 35, 9, 1, 1, 9]

private def vertices111 : Vector code111.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code111.extra 4))⟩]

private def edges111 : List (code111.Vertex × code111.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code111.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code111.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code111.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code111.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inl 3)]

private def code112 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 3, 3].get⟩

private def adj112 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 7], [9, 10, 12], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [3, 8], [3, 11], [10, 12], [3, 11]]

private def witness112 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (2, 2), (8, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled112 : Vector Nat 13 := #v[0, 38, 74, 55, 4, 2, 16, 72, 70, 64, 10, 1, 10]

private def vertices112 : Vector code112.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩]

private def edges112 : List (code112.Vertex × code112.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code112.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code112.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code112.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code112.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inl 3)]

private def code113 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 0, 5].get⟩

private def adj113 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 8, 12], [1, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness113 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (7, 4), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled113 : Vector Nat 13 := #v[0, 88, 158, 148, 26, 10, 20, 46, 50, 22, 8, 22, 50]

private def vertices113 : Vector code113.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code113.extra 4))⟩]

private def edges113 : List (code113.Vertex × code113.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code113.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code113.extra 4))⟩, Sum.inl 3)]

private def code114 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 1, 4].get⟩

private def adj114 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 7, 8], [8, 9, 12], [1, 5], [4, 6], [5, 7], [2, 6], [2, 3], [3, 10], [9, 11], [10, 12], [3, 11]]

private def witness114 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled114 : Vector Nat 13 := #v[0, 44, 79, 66, 13, 5, 10, 23, 70, 18, 2, 2, 18]

private def vertices114 : Vector code114.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code114.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code114.extra 4))⟩]

private def edges114 : List (code114.Vertex × code114.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code114.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code114.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 291, 561, 821],
  [16, 288, 291, 562, 820],
  [16, 288, 291, 563, 819],
  [16, 288, 292, 560, 821],
  [16, 288, 292, 561, 820]
]

macro "mostafaReplayScoreK4From0110To0115" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code110 adj110 witness110 scaled110 2 vertices110 edges110 [16, 288, 291, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code111 adj111 witness111 scaled111 1 vertices111 edges111 [16, 288, 291, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code112 adj112 witness112 scaled112 2 vertices112 edges112 [16, 288, 291, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code113 adj113 witness113 scaled113 4 vertices113 edges113 [16, 288, 292, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code114 adj114 witness114 scaled114 2 vertices114 edges114 [16, 288, 292, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0110To0115

namespace ScoreK4From0115To0120

private def code115 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 2, 3].get⟩

private def adj115 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 7, 8], [9, 10, 12], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [3, 8], [3, 11], [10, 12], [3, 11]]

private def witness115 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 2), (3, 2), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (8, 4), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled115 : Vector Nat 13 := #v[0, 88, 158, 110, 26, 10, 20, 46, 140, 128, 20, 2, 20]

private def vertices115 : Vector code115.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code115.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code115.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code115.extra 4))⟩]

private def edges115 : List (code115.Vertex × code115.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code115.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code115.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code115.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code115.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code115.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code115.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code115.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code115.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code115.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code115.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code115.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code115.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code115.extra 4))⟩, Sum.inl 3)]

private def code116 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 0, 4].get⟩

private def adj116 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 9, 12], [1, 5], [4, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [3, 11]]

private def witness116 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled116 : Vector Nat 13 := #v[0, 24, 40, 33, 10, 4, 3, 8, 14, 9, 1, 1, 9]

private def vertices116 : Vector code116.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code116.extra 4))⟩]

private def edges116 : List (code116.Vertex × code116.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code116.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code116.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code116.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code116.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code116.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code116.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code116.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code116.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code116.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code116.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inl 3)]

private def code117 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 1, 3].get⟩

private def adj117 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 8, 9], [8, 10, 12], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [2, 7], [3, 11], [10, 12], [3, 11]]

private def witness117 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 2), (7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled117 : Vector Nat 13 := #v[0, 48, 80, 55, 20, 8, 6, 16, 64, 28, 10, 1, 10]

private def vertices117 : Vector code117.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code117.extra 4))⟩]

private def edges117 : List (code117.Vertex × code117.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code117.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code117.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code117.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code117.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code117.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code117.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code117.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code117.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code117.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code117.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code117.extra 4))⟩, Sum.inl 3)]

private def code118 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 6, 0, 3].get⟩

private def adj118 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 12], [2, 9, 11], [1, 5], [4, 6], [5, 7], [6, 8], [7, 12], [3, 10], [9, 11], [3, 10], [2, 8]]

private def witness118 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 2)], #v[(4, 1), (3, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 4), (6, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]

private def scaled118 : Vector Nat 13 := #v[0, 102, 156, 110, 52, 32, 20, 26, 44, 20, 2, 20, 64]

private def vertices118 : Vector code118.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code118.extra 2))⟩]

private def edges118 : List (code118.Vertex × code118.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code118.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code118.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code118.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code118.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code118.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code118.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code118.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code118.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code118.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code118.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inl 3)]

private def code119 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 0, 7].get⟩

private def adj119 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 5], [1, 2], [2, 6, 12], [1, 2], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness119 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 4), (7, 4), (5, 2), (6, 2), (4, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled119 : Vector Nat 13 := #v[0, 46, 130, 36, 158, 36, 68, 48, 28, 18, 28, 48, 68]

private def vertices119 : Vector code119.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code119.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code119.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code119.extra 4))⟩]

private def edges119 : List (code119.Vertex × code119.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code119.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code119.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code119.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code119.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code119.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code119.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 292, 562, 819],
  [16, 288, 293, 560, 820],
  [16, 288, 293, 561, 819],
  [16, 288, 294, 560, 819],
  [16, 289, 289, 560, 823]
]

macro "mostafaReplayScoreK4From0115To0120" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code115 adj115 witness115 scaled115 4 vertices115 edges115 [16, 288, 292, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code116 adj116 witness116 scaled116 1 vertices116 edges116 [16, 288, 293, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code117 adj117 witness117 scaled117 2 vertices117 edges117 [16, 288, 293, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code118 adj118 witness118 scaled118 4 vertices118 edges118 [16, 288, 294, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code119 adj119 witness119 scaled119 4 vertices119 edges119 [16, 289, 289, 560, 823]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0115To0120

namespace ScoreK4From0120To0125

private def code120 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 1, 6].get⟩

private def adj120 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [6, 7, 12], [1, 2], [2, 4], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness120 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled120 : Vector Nat 13 := #v[0, 23, 65, 18, 78, 18, 70, 30, 18, 6, 6, 18, 30]

private def vertices120 : Vector code120.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code120.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code120.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code120.extra 4))⟩]

private def edges120 : List (code120.Vertex × code120.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code120.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code120.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code120.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code120.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code120.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code120.extra 4))⟩, Sum.inl 3)]

private def code121 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 2, 5].get⟩

private def adj121 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [7, 8, 12], [1, 2], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness121 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (6, 2), (7, 2), (3, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled121 : Vector Nat 13 := #v[0, 46, 130, 36, 148, 36, 140, 144, 50, 22, 8, 22, 50]

private def vertices121 : Vector code121.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code121.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code121.extra 4))⟩]

private def edges121 : List (code121.Vertex × code121.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code121.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code121.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code121.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code121.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code121.extra 4))⟩, Sum.inl 3)]

private def code122 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 3, 4].get⟩

private def adj122 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [8, 9, 12], [1, 2], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness122 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled122 : Vector Nat 13 := #v[0, 23, 65, 18, 66, 18, 70, 72, 70, 18, 2, 2, 18]

private def vertices122 : Vector code122.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code122.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code122.extra 4))⟩]

private def edges122 : List (code122.Vertex × code122.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code122.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code122.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code122.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code122.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inl 3)]

private def code123 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 4, 3].get⟩

private def adj123 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [9, 10, 12], [1, 2], [2, 7], [6, 8], [7, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness123 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (8, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (7, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (0, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 4), (9, 4), (7, 2), (8, 2), (2, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled123 : Vector Nat 13 := #v[0, 46, 130, 36, 110, 36, 140, 144, 140, 128, 20, 2, 20]

private def vertices123 : Vector code123.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code123.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code123.extra 4))⟩]

private def edges123 : List (code123.Vertex × code123.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code123.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code123.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code123.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code123.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code123.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code123.extra 4))⟩, Sum.inl 3)]

private def code124 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 0, 6].get⟩

private def adj124 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 7, 12], [1, 6], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness124 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled124 : Vector Nat 13 := #v[0, 12, 36, 16, 39, 2, 8, 15, 9, 3, 3, 9, 15]

private def vertices124 : Vector code124.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code124.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code124.extra 4))⟩]

private def edges124 : List (code124.Vertex × code124.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code124.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code124.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code124.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 289, 561, 822],
  [16, 289, 289, 562, 821],
  [16, 289, 289, 563, 820],
  [16, 289, 289, 564, 819],
  [16, 289, 290, 560, 822]
]

macro "mostafaReplayScoreK4From0120To0125" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code120 adj120 witness120 scaled120 2 vertices120 edges120 [16, 289, 289, 561, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code121 adj121 witness121 scaled121 4 vertices121 edges121 [16, 289, 289, 562, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code122 adj122 witness122 scaled122 2 vertices122 edges122 [16, 289, 289, 563, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code123 adj123 witness123 scaled123 4 vertices123 edges123 [16, 289, 289, 564, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code124 adj124 witness124 scaled124 1 vertices124 edges124 [16, 289, 290, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0120To0125

namespace ScoreK4From0125To0130

private def code125 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 1, 5].get⟩

private def adj125 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [7, 8, 12], [1, 6], [2, 5], [2, 4], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness125 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled125 : Vector Nat 13 := #v[0, 24, 72, 32, 74, 4, 16, 72, 25, 11, 4, 11, 25]

private def vertices125 : Vector code125.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code125.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code125.extra 4))⟩]

private def edges125 : List (code125.Vertex × code125.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code125.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code125.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code125.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code125.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code125.extra 4))⟩, Sum.inl 3)]

private def code126 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 2, 4].get⟩

private def adj126 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [8, 9, 12], [1, 6], [2, 5], [2, 8], [4, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness126 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled126 : Vector Nat 13 := #v[0, 12, 36, 16, 33, 2, 8, 36, 35, 9, 1, 1, 9]

private def vertices126 : Vector code126.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code126.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code126.extra 4))⟩]

private def edges126 : List (code126.Vertex × code126.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code126.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code126.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code126.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code126.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code126.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code126.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code126.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code126.extra 4))⟩, Sum.inl 3)]

private def code127 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 3, 3].get⟩

private def adj127 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [9, 10, 12], [1, 6], [2, 5], [2, 8], [7, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness127 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (2, 2), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled127 : Vector Nat 13 := #v[0, 24, 72, 32, 55, 4, 16, 72, 70, 64, 10, 1, 10]

private def vertices127 : Vector code127.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code127.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code127.extra 4))⟩]

private def edges127 : List (code127.Vertex × code127.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code127.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code127.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code127.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code127.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code127.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code127.extra 4))⟩, Sum.inl 3)]

private def code128 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 0, 5].get⟩

private def adj128 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 8, 12], [1, 6], [5, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness128 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (7, 4), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled128 : Vector Nat 13 := #v[0, 64, 154, 74, 148, 14, 22, 44, 50, 22, 8, 22, 50]

private def vertices128 : Vector code128.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code128.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code128.extra 4))⟩]

private def edges128 : List (code128.Vertex × code128.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code128.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code128.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code128.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code128.extra 4))⟩, Sum.inl 3)]

private def code129 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 1, 4].get⟩

private def adj129 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [8, 9, 12], [1, 6], [5, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness129 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled129 : Vector Nat 13 := #v[0, 32, 77, 37, 66, 7, 11, 22, 70, 18, 2, 2, 18]

private def vertices129 : Vector code129.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code129.extra 4))⟩]

private def edges129 : List (code129.Vertex × code129.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code129.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code129.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code129.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code129.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code129.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code129.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code129.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code129.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code129.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 290, 561, 821],
  [16, 289, 290, 562, 820],
  [16, 289, 290, 563, 819],
  [16, 289, 291, 560, 821],
  [16, 289, 291, 561, 820]
]

macro "mostafaReplayScoreK4From0125To0130" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code125 adj125 witness125 scaled125 2 vertices125 edges125 [16, 289, 290, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code126 adj126 witness126 scaled126 1 vertices126 edges126 [16, 289, 290, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code127 adj127 witness127 scaled127 2 vertices127 edges127 [16, 289, 290, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code128 adj128 witness128 scaled128 4 vertices128 edges128 [16, 289, 291, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code129 adj129 witness129 scaled129 2 vertices129 edges129 [16, 289, 291, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0125To0130

namespace ScoreK4From0130To0135

private def code130 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 2, 3].get⟩

private def adj130 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [9, 10, 12], [1, 6], [5, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness130 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (6, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (8, 4), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled130 : Vector Nat 13 := #v[0, 64, 154, 74, 110, 14, 22, 44, 140, 128, 20, 2, 20]

private def vertices130 : Vector code130.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code130.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code130.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code130.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code130.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code130.extra 4))⟩]

private def edges130 : List (code130.Vertex × code130.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code130.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code130.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code130.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code130.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code130.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code130.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code130.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code130.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code130.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code130.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code130.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code130.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code130.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inl 3)]

private def code131 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 0, 4].get⟩

private def adj131 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 9, 12], [1, 6], [5, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness131 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled131 : Vector Nat 13 := #v[0, 19, 39, 20, 33, 5, 4, 8, 13, 9, 1, 1, 9]

private def vertices131 : Vector code131.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code131.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code131.extra 4))⟩]

private def edges131 : List (code131.Vertex × code131.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code131.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code131.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code131.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code131.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code131.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code131.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code131.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code131.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code131.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code131.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code131.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code131.extra 4))⟩, Sum.inl 3)]

private def code132 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 1, 3].get⟩

private def adj132 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [9, 10, 12], [1, 6], [5, 7], [6, 8], [2, 7], [2, 4], [4, 11], [10, 12], [4, 11]]

private def witness132 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled132 : Vector Nat 13 := #v[0, 38, 78, 40, 55, 10, 8, 16, 26, 64, 10, 1, 10]

private def vertices132 : Vector code132.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code132.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code132.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code132.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code132.extra 4))⟩]

private def edges132 : List (code132.Vertex × code132.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code132.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code132.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code132.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code132.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code132.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code132.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code132.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code132.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code132.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code132.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code132.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code132.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code132.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code132.extra 4))⟩, Sum.inl 3)]

private def code133 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 5, 0, 3].get⟩

private def adj133 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 10, 12], [1, 6], [5, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [4, 11]]

private def witness133 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled133 : Vector Nat 13 := #v[0, 86, 152, 84, 110, 36, 24, 28, 42, 60, 20, 2, 20]

private def vertices133 : Vector code133.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code133.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code133.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code133.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code133.extra 4))⟩]

private def edges133 : List (code133.Vertex × code133.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code133.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code133.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code133.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code133.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code133.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code133.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code133.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code133.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code133.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code133.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code133.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code133.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code133.extra 4))⟩, Sum.inl 3)]

private def code134 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 0, 5].get⟩

private def adj134 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [4, 5, 7], [1, 5], [2, 8, 12], [2, 3], [1, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness134 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 4), (7, 4), (4, 2), (6, 2), (3, 2), (5, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled134 : Vector Nat 13 := #v[0, 52, 152, 38, 148, 58, 38, 58, 50, 22, 8, 22, 50]

private def vertices134 : Vector code134.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code134.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code134.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code134.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code134.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code134.extra 4))⟩]

private def edges134 : List (code134.Vertex × code134.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code134.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code134.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code134.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code134.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code134.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code134.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code134.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code134.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code134.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code134.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code134.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code134.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code134.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 291, 562, 819],
  [16, 289, 292, 560, 820],
  [16, 289, 292, 561, 819],
  [16, 289, 293, 560, 819],
  [16, 290, 290, 560, 821]
]

macro "mostafaReplayScoreK4From0130To0135" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code130 adj130 witness130 scaled130 4 vertices130 edges130 [16, 289, 291, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code131 adj131 witness131 scaled131 1 vertices131 edges131 [16, 289, 292, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code132 adj132 witness132 scaled132 2 vertices132 edges132 [16, 289, 292, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code133 adj133 witness133 scaled133 4 vertices133 edges133 [16, 289, 293, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code134 adj134 witness134 scaled134 4 vertices134 edges134 [16, 290, 290, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0130To0135

namespace ScoreK4From0135To0140

private def code135 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 1, 4].get⟩

private def adj135 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [8, 9, 12], [2, 3], [1, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness135 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled135 : Vector Nat 13 := #v[0, 26, 76, 19, 66, 29, 19, 29, 70, 18, 2, 2, 18]

private def vertices135 : Vector code135.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code135.extra 4))⟩]

private def edges135 : List (code135.Vertex × code135.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code135.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code135.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code135.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code135.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code135.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code135.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inl 3)]

private def code136 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 2, 3].get⟩

private def adj136 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [9, 10, 12], [2, 3], [1, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness136 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (7, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (6, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (0, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (5, 2), (7, 2), (2, 2), (6, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled136 : Vector Nat 13 := #v[0, 52, 152, 38, 110, 58, 38, 58, 140, 128, 20, 2, 20]

private def vertices136 : Vector code136.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code136.extra 4))⟩]

private def edges136 : List (code136.Vertex × code136.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code136.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code136.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code136.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code136.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code136.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inl 3)]

private def code137 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 0, 4].get⟩

private def adj137 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 9, 12], [2, 3], [1, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness137 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled137 : Vector Nat 13 := #v[0, 14, 38, 15, 33, 19, 5, 9, 13, 9, 1, 1, 9]

private def vertices137 : Vector code137.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code137.extra 4))⟩]

private def edges137 : List (code137.Vertex × code137.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code137.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code137.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code137.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code137.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code137.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inl 3)]

private def code138 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 1, 3].get⟩

private def adj138 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [9, 10, 12], [2, 3], [1, 7], [6, 8], [2, 7], [2, 4], [4, 11], [10, 12], [4, 11]]

private def witness138 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (5, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled138 : Vector Nat 13 := #v[0, 28, 76, 30, 55, 38, 10, 18, 26, 64, 10, 1, 10]

private def vertices138 : Vector code138.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code138.extra 4))⟩]

private def edges138 : List (code138.Vertex × code138.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code138.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code138.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code138.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code138.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code138.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code138.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inl 3)]

private def code139 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 4, 0, 3].get⟩

private def adj139 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 10, 12], [2, 3], [1, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [4, 11]]

private def witness139 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (7, 4), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled139 : Vector Nat 13 := #v[0, 70, 148, 68, 110, 80, 28, 32, 44, 58, 20, 2, 20]

private def vertices139 : Vector code139.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code139.extra 4))⟩]

private def edges139 : List (code139.Vertex × code139.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code139.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code139.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code139.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 290, 290, 561, 820],
  [16, 290, 290, 562, 819],
  [16, 290, 291, 560, 820],
  [16, 290, 291, 561, 819],
  [16, 290, 292, 560, 819]
]

macro "mostafaReplayScoreK4From0135To0140" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code135 adj135 witness135 scaled135 2 vertices135 edges135 [16, 290, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code136 adj136 witness136 scaled136 4 vertices136 edges136 [16, 290, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code137 adj137 witness137 scaled137 1 vertices137 edges137 [16, 290, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code138 adj138 witness138 scaled138 2 vertices138 edges138 [16, 290, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code139 adj139 witness139 scaled139 4 vertices139 edges139 [16, 290, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0135To0140
