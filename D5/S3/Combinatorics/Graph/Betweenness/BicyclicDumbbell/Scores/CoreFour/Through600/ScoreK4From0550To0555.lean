/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0550To0555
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

namespace ScoreK4From0550To0555

private def code550 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 3, 5].get⟩

private def adj550 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 8, 12], [1, 3], [2, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness550 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (6, 2), (3, 2), (4, 2), (7, 2), (8, 4), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled550 : Vector Nat 13 := #v[0, 156, 110, 148, 144, 20, 2, 20, 50, 22, 8, 22, 50]

private def vertices550 : Vector code550.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code550.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code550.extra 4))⟩]

private def edges550 : List (code550.Vertex × code550.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code550.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code550.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code550.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code550.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code550.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inl 3)]

private def code551 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 4, 4].get⟩

private def adj551 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 9, 12], [1, 3], [2, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [3, 11]]

private def witness551 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled551 : Vector Nat 13 := #v[0, 41, 33, 33, 35, 9, 1, 1, 9, 9, 1, 1, 9]

private def vertices551 : Vector code551.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code551.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code551.extra 4))⟩]

private def edges551 : List (code551.Vertex × code551.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code551.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code551.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code551.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code551.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code551.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code551.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code551.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code551.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code551.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code551.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inl 3)]

private def code552 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 5, 3].get⟩

private def adj552 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 9], [4, 10, 12], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [2, 8], [3, 11], [10, 12], [3, 11]]

private def witness552 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled552 : Vector Nat 13 := #v[0, 164, 148, 110, 128, 50, 22, 8, 22, 50, 20, 2, 20]

private def vertices552 : Vector code552.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code552.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code552.extra 4))⟩]

private def edges552 : List (code552.Vertex × code552.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code552.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code552.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code552.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code552.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code552.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inl 3)]

private def code553 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 3, 4].get⟩

private def adj553 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 9, 12], [1, 5], [3, 4], [2, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [3, 11]]

private def witness553 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled553 : Vector Nat 13 := #v[0, 78, 55, 66, 72, 70, 10, 1, 10, 18, 2, 2, 18]

private def vertices553 : Vector code553.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code553.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code553.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code553.extra 4))⟩]

private def edges553 : List (code553.Vertex × code553.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code553.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code553.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code553.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code553.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code553.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code553.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code553.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code553.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code553.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code553.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code553.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inl 3)]

private def code554 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 4, 3].get⟩

private def adj554 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 9], [5, 10, 12], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [2, 8], [3, 11], [10, 12], [3, 11]]

private def witness554 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 2), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled554 : Vector Nat 13 := #v[0, 82, 66, 55, 70, 64, 18, 2, 2, 18, 10, 1, 10]

private def vertices554 : Vector code554.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code554.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code554.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code554.extra 4))⟩]

private def edges554 : List (code554.Vertex × code554.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code554.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code554.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code554.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code554.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code554.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code554.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code554.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code554.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code554.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code554.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code554.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 305, 547, 821],
  [16, 288, 305, 548, 820],
  [16, 288, 305, 549, 819],
  [16, 288, 306, 547, 820],
  [16, 288, 306, 548, 819]
]

macro "mostafaReplayScoreK4From0550To0555" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code550 adj550 witness550 scaled550 4 vertices550 edges550 [16, 288, 305, 547, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code551 adj551 witness551 scaled551 1 vertices551 edges551 [16, 288, 305, 548, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code552 adj552 witness552 scaled552 4 vertices552 edges552 [16, 288, 305, 549, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code553 adj553 witness553 scaled553 2 vertices553 edges553 [16, 288, 306, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code554 adj554 witness554 scaled554 2 vertices554 edges554 [16, 288, 306, 548, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0550To0555
