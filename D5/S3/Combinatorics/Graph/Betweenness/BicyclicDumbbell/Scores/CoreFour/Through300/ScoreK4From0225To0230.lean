/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0225To0230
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

namespace ScoreK4From0225To0230

private def code225 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 5, 1, 3].get⟩

private def adj225 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 9, 10], [1, 2], [9, 11, 13], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [2, 8], [4, 12], [11, 13], [4, 12]]

private def witness225 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 2), (8, 4), (7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled225 : Vector Nat 14 := #v[0, 96, 184, 98, 122, 38, 24, 30, 48, 144, 70, 22, 2, 22]

private def vertices225 : Vector code225.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code225.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code225.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code225.extra 4))⟩]

private def edges225 : List (code225.Vertex × code225.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code225.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code225.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code225.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code225.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code225.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code225.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code225.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code225.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code225.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code225.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code225.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code225.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code225.extra 4))⟩, Sum.inl 3)]

private def code226 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 6, 0, 3].get⟩

private def adj226 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 13], [1, 2], [2, 10, 12], [1, 6], [5, 7], [6, 8], [7, 9], [8, 13], [4, 11], [10, 12], [4, 11], [2, 9]]

private def witness226 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]

private def scaled226 : Vector Nat 14 := #v[0, 52, 88, 50, 61, 26, 16, 14, 20, 28, 11, 1, 11, 38]

private def vertices226 : Vector code226.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code226.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code226.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code226.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code226.extra 2))⟩]

private def edges226 : List (code226.Vertex × code226.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code226.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code226.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code226.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code226.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code226.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code226.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code226.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code226.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code226.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code226.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code226.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code226.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code226.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code226.extra 4))⟩, Sum.inl 3)]

private def code227 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 0, 6].get⟩

private def adj227 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [4, 5, 7], [1, 5], [2, 8, 13], [2, 3], [1, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness227 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (3, 1), (5, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (3, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled227 : Vector Nat 14 := #v[0, 28, 88, 21, 90, 33, 21, 33, 34, 20, 6, 6, 20, 34]

private def vertices227 : Vector code227.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code227.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code227.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code227.extra 4))⟩]

private def edges227 : List (code227.Vertex × code227.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code227.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code227.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code227.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code227.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code227.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code227.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code227.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code227.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code227.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code227.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code227.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code227.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code227.extra 4))⟩, Sum.inl 3)]

private def code228 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 1, 5].get⟩

private def adj228 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [8, 9, 13], [2, 3], [1, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness228 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 4), (8, 4), (5, 2), (7, 2), (3, 2), (6, 2), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled228 : Vector Nat 14 := #v[0, 56, 176, 42, 168, 66, 42, 66, 168, 56, 24, 8, 24, 56]

private def vertices228 : Vector code228.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code228.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code228.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code228.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code228.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code228.extra 4))⟩]

private def edges228 : List (code228.Vertex × code228.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code228.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code228.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code228.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code228.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code228.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code228.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code228.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code228.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code228.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code228.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code228.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code228.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code228.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code228.extra 4))⟩, Sum.inl 3)]

private def code229 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 2, 4].get⟩

private def adj229 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [9, 10, 13], [2, 3], [1, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness229 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (7, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (6, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (0, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (2, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 1), (7, 1), (2, 1), (6, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled229 : Vector Nat 14 := #v[0, 28, 88, 21, 74, 33, 21, 33, 84, 80, 20, 2, 2, 20]

private def vertices229 : Vector code229.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code229.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code229.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code229.extra 4))⟩]

private def edges229 : List (code229.Vertex × code229.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code229.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code229.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code229.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code229.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code229.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code229.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code229.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code229.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code229.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code229.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code229.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 293, 561, 819],
  [16, 289, 294, 560, 819],
  [16, 290, 290, 560, 822],
  [16, 290, 290, 561, 821],
  [16, 290, 290, 562, 820]
]

macro "mostafaReplayScoreK4From0225To0230" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code225 adj225 witness225 scaled225 4 vertices225 edges225 [16, 289, 293, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code226 adj226 witness226 scaled226 2 vertices226 edges226 [16, 289, 294, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code227 adj227 witness227 scaled227 2 vertices227 edges227 [16, 290, 290, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code228 adj228 witness228 scaled228 4 vertices228 edges228 [16, 290, 290, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code229 adj229 witness229 scaled229 2 vertices229 edges229 [16, 290, 290, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0225To0230
