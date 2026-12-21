/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0130To0135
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
