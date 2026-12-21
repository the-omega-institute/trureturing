/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0565To0570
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

namespace ScoreK4From0565To0570

private def code565 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 1, 3, 3].get⟩

private def adj565 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 10, 12], [2, 5], [4, 8], [7, 9], [4, 8], [5, 11], [10, 12], [5, 11]]

private def witness565 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 4), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled565 : Vector Nat 13 := #v[0, 44, 188, 80, 110, 110, 128, 20, 2, 20, 20, 2, 20]

private def vertices565 : Vector code565.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code565.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code565.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code565.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code565.extra 4))⟩]

private def edges565 : List (code565.Vertex × code565.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code565.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code565.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code565.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code565.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code565.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code565.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code565.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code565.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code565.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code565.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code565.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code565.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inl 3)]

private def code566 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[3, 0, 0, 3, 3].get⟩

private def adj566 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 9], [2, 10, 12], [2, 3], [4, 8], [7, 9], [4, 8], [5, 11], [10, 12], [5, 11]]

private def witness566 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (4, 2), (2, 2), (4, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled566 : Vector Nat 13 := #v[0, 44, 192, 80, 110, 110, 108, 20, 2, 20, 20, 2, 20]

private def vertices566 : Vector code566.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code566.extra 4))⟩]

private def edges566 : List (code566.Vertex × code566.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code566.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code566.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code566.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code566.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code566.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code566.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code566.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code566.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code566.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inl 3)]

private def code567 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 3, 7].get⟩

private def adj567 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 7, 13], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness567 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (6, 2), (4, 2), (7, 2), (8, 4), (7, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled567 : Vector Nat 14 := #v[0, 176, 122, 186, 22, 2, 22, 78, 54, 30, 18, 30, 54, 78]

private def vertices567 : Vector code567.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code567.extra 4))⟩]

private def edges567 : List (code567.Vertex × code567.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code567.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code567.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code567.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inl 3)]

private def code568 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 4, 6].get⟩

private def adj568 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 8, 13], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness568 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled568 : Vector Nat 14 := #v[0, 47, 37, 45, 10, 1, 1, 10, 17, 10, 3, 3, 10, 17]

private def vertices568 : Vector code568.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code568.extra 4))⟩]

private def edges568 : List (code568.Vertex × code568.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code568.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code568.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code568.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code568.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inl 3)]

private def code569 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 5, 5].get⟩

private def adj569 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 8], [1, 9, 13], [2, 5], [4, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness569 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled569 : Vector Nat 14 := #v[0, 192, 168, 168, 56, 24, 8, 24, 56, 56, 24, 8, 24, 56]

private def vertices569 : Vector code569.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code569.extra 4))⟩]

private def edges569 : List (code569.Vertex × code569.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 288, 305, 547, 819],
  [19, 288, 304, 547, 819],
  [16, 288, 304, 547, 823],
  [16, 288, 304, 548, 822],
  [16, 288, 304, 549, 821]
]

macro "mostafaReplayScoreK4From0565To0570" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code565 adj565 witness565 scaled565 4 vertices565 edges565 [18, 288, 305, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code566 adj566 witness566 scaled566 4 vertices566 edges566 [19, 288, 304, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code567 adj567 witness567 scaled567 4 vertices567 edges567 [16, 288, 304, 547, 823]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code568 adj568 witness568 scaled568 1 vertices568 edges568 [16, 288, 304, 548, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code569 adj569 witness569 scaled569 4 vertices569 edges569 [16, 288, 304, 549, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0565To0570
