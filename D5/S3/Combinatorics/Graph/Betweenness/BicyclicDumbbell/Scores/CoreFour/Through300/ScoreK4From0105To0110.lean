/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0105To0110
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
