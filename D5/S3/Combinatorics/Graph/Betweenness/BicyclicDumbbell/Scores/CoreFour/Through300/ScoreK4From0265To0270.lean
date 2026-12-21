/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0265To0270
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

namespace ScoreK4From0265To0270

private def code265 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 1, 4].get⟩

private def adj265 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [9, 10, 13], [2, 7], [6, 8], [3, 7], [3, 5], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness265 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled265 : Vector Nat 14 := #v[0, 24, 54, 90, 52, 74, 10, 12, 22, 80, 20, 2, 2, 20]

private def vertices265 : Vector code265.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code265.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code265.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code265.extra 4))⟩]

private def edges265 : List (code265.Vertex × code265.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code265.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code265.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code265.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code265.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code265.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code265.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code265.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code265.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code265.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code265.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code265.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code265.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code265.extra 4))⟩, Sum.inl 3)]

private def code266 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 3, 2, 3].get⟩

private def adj266 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [10, 11, 13], [2, 7], [6, 8], [3, 7], [3, 10], [5, 9], [5, 12], [11, 13], [5, 12]]

private def witness266 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (6, 2), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (8, 4), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled266 : Vector Nat 14 := #v[0, 48, 108, 180, 104, 122, 20, 24, 44, 160, 144, 22, 2, 22]

private def vertices266 : Vector code266.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code266.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code266.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code266.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code266.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code266.extra 4))⟩]

private def edges266 : List (code266.Vertex × code266.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code266.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code266.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code266.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code266.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code266.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code266.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code266.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code266.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code266.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code266.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code266.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code266.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code266.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code266.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code266.extra 4))⟩, Sum.inl 3)]

private def code267 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 4, 0, 4].get⟩

private def adj267 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 10, 13], [2, 7], [6, 8], [7, 9], [3, 8], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness267 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled267 : Vector Nat 14 := #v[0, 12, 30, 45, 27, 37, 7, 5, 8, 13, 10, 1, 1, 10]

private def vertices267 : Vector code267.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code267.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code267.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code267.extra 4))⟩]

private def edges267 : List (code267.Vertex × code267.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code267.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code267.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code267.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code267.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code267.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code267.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code267.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code267.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code267.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code267.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code267.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code267.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code267.extra 4))⟩, Sum.inl 3)]

private def code268 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 4, 1, 3].get⟩

private def adj268 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 10], [2, 3], [10, 11, 13], [2, 7], [6, 8], [7, 9], [3, 8], [3, 5], [5, 12], [11, 13], [5, 12]]

private def witness268 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled268 : Vector Nat 14 := #v[0, 24, 60, 90, 54, 61, 14, 10, 16, 26, 72, 11, 1, 11]

private def vertices268 : Vector code268.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code268.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code268.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code268.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code268.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code268.extra 4))⟩]

private def edges268 : List (code268.Vertex × code268.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code268.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code268.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code268.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code268.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code268.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code268.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code268.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code268.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code268.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code268.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code268.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code268.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code268.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code268.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code268.extra 4))⟩, Sum.inl 3)]

private def code269 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 5, 0, 3].get⟩

private def adj269 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 10], [2, 3], [3, 11, 13], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9], [5, 12], [11, 13], [5, 12]]

private def witness269 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled269 : Vector Nat 14 := #v[0, 48, 130, 174, 110, 122, 46, 30, 30, 42, 62, 22, 2, 22]

private def vertices269 : Vector code269.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code269.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code269.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code269.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code269.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code269.extra 4))⟩]

private def edges269 : List (code269.Vertex × code269.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code269.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code269.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code269.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code269.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code269.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code269.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code269.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code269.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code269.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code269.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 289, 291, 561, 820],
  [17, 289, 291, 562, 819],
  [17, 289, 292, 560, 820],
  [17, 289, 292, 561, 819],
  [17, 289, 293, 560, 819]
]

macro "mostafaReplayScoreK4From0265To0270" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code265 adj265 witness265 scaled265 2 vertices265 edges265 [17, 289, 291, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code266 adj266 witness266 scaled266 4 vertices266 edges266 [17, 289, 291, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code267 adj267 witness267 scaled267 1 vertices267 edges267 [17, 289, 292, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code268 adj268 witness268 scaled268 2 vertices268 edges268 [17, 289, 292, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code269 adj269 witness269 scaled269 4 vertices269 edges269 [17, 289, 293, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0265To0270
