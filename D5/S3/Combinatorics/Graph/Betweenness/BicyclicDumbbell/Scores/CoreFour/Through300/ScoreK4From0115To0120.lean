/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0115To0120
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
