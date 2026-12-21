/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0025To0030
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

namespace ScoreK4From0025To0030

private def code25 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 1, 4].get⟩

private def adj25 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [6, 7, 10], [1, 2], [2, 4], [4, 8], [7, 9], [8, 10], [4, 9]]

private def witness25 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled25 : Vector Nat 11 := #v[0, 19, 49, 14, 50, 14, 50, 14, 2, 2, 14]

private def vertices25 : Vector code25.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code25.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code25.extra 4))⟩]

private def edges25 : List (code25.Vertex × code25.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code25.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code25.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code25.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code25.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code25.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code25.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inl 3)]

private def code26 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 2, 3].get⟩

private def adj26 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [7, 8, 10], [1, 2], [2, 7], [4, 6], [4, 9], [8, 10], [4, 9]]

private def witness26 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (5, 2), (6, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled26 : Vector Nat 11 := #v[0, 38, 98, 28, 86, 28, 100, 96, 16, 2, 16]

private def vertices26 : Vector code26.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code26.extra 4))⟩]

private def edges26 : List (code26.Vertex × code26.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code26.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code26.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code26.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inl 3)]

private def code27 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 0, 4].get⟩

private def adj27 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 7, 10], [1, 6], [2, 5], [4, 8], [7, 9], [8, 10], [4, 9]]

private def witness27 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled27 : Vector Nat 11 := #v[0, 10, 26, 12, 25, 2, 6, 7, 1, 1, 7]

private def vertices27 : Vector code27.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code27.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code27.extra 4))⟩]

private def edges27 : List (code27.Vertex × code27.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code27.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code27.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code27.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inl 3)]

private def code28 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 1, 3].get⟩

private def adj28 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [7, 8, 10], [1, 6], [2, 5], [2, 4], [4, 9], [8, 10], [4, 9]]

private def witness28 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled28 : Vector Nat 11 := #v[0, 20, 52, 24, 43, 4, 12, 48, 8, 1, 8]

private def vertices28 : Vector code28.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code28.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code28.extra 4))⟩]

private def edges28 : List (code28.Vertex × code28.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code28.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code28.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code28.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code28.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code28.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inl 3)]

private def code29 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 0, 3].get⟩

private def adj29 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 8, 10], [1, 6], [5, 7], [2, 6], [4, 9], [8, 10], [4, 9]]

private def witness29 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled29 : Vector Nat 11 := #v[0, 52, 106, 54, 86, 14, 18, 32, 16, 2, 16]

private def vertices29 : Vector code29.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code29.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code29.extra 4))⟩]

private def edges29 : List (code29.Vertex × code29.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code29.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code29.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code29.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code29.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code29.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 289, 561, 820],
  [16, 289, 289, 562, 819],
  [16, 289, 290, 560, 820],
  [16, 289, 290, 561, 819],
  [16, 289, 291, 560, 819]
]

macro "mostafaReplayScoreK4From0025To0030" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code25 adj25 witness25 scaled25 2 vertices25 edges25 [16, 289, 289, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code26 adj26 witness26 scaled26 4 vertices26 edges26 [16, 289, 289, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code27 adj27 witness27 scaled27 1 vertices27 edges27 [16, 289, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code28 adj28 witness28 scaled28 2 vertices28 edges28 [16, 289, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code29 adj29 witness29 scaled29 4 vertices29 edges29 [16, 289, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0025To0030
