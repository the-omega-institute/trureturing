/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0540To0545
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

namespace ScoreK4From0540To0545

private def code540 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 4, 4].get⟩

private def adj540 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 8, 11], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness540 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled540 : Vector Nat 12 := #v[0, 35, 29, 29, 8, 1, 1, 8, 8, 1, 1, 8]

private def vertices540 : Vector code540.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code540.extra 4))⟩]

private def edges540 : List (code540.Vertex × code540.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code540.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code540.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code540.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code540.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code540.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code540.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code540.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code540.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code540.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code540.extra 4))⟩, Sum.inl 3)]

private def code541 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 3, 4].get⟩

private def adj541 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 8, 11], [1, 3], [2, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness541 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled541 : Vector Nat 12 := #v[0, 68, 49, 58, 60, 9, 1, 9, 16, 2, 2, 16]

private def vertices541 : Vector code541.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code541.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code541.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code541.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code541.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code541.extra 4))⟩]

private def edges541 : List (code541.Vertex × code541.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code541.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code541.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code541.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code541.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code541.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code541.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code541.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code541.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code541.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code541.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code541.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code541.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code541.extra 4))⟩, Sum.inl 3)]

private def code542 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 4, 3].get⟩

private def adj542 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 9, 11], [1, 3], [2, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [3, 10]]

private def witness542 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled542 : Vector Nat 12 := #v[0, 70, 58, 49, 56, 16, 2, 2, 16, 9, 1, 9]

private def vertices542 : Vector code542.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code542.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code542.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code542.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code542.extra 4))⟩]

private def edges542 : List (code542.Vertex × code542.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code542.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code542.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code542.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code542.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code542.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code542.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code542.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code542.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code542.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code542.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code542.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code542.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code542.extra 4))⟩, Sum.inl 3)]

private def code543 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 3, 3].get⟩

private def adj543 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 9, 11], [1, 5], [3, 4], [2, 7], [6, 8], [2, 7], [3, 10], [9, 11], [3, 10]]

private def witness543 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled543 : Vector Nat 12 := #v[0, 136, 98, 98, 120, 112, 18, 2, 18, 18, 2, 18]

private def vertices543 : Vector code543.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code543.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code543.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code543.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code543.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code543.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code543.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code543.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code543.extra 4))⟩]

private def edges543 : List (code543.Vertex × code543.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code543.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code543.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code543.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code543.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code543.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code543.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code543.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code543.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code543.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code543.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code543.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code543.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code543.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code543.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code543.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code543.extra 4))⟩, Sum.inl 3)]

private def code544 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 1, 3, 3].get⟩

private def adj544 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 9, 11], [1, 4], [2, 7], [6, 8], [2, 7], [4, 10], [9, 11], [4, 10]]

private def witness544 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (6, 2), (5, 2), (2, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled544 : Vector Nat 12 := #v[0, 140, 98, 112, 98, 112, 18, 2, 18, 18, 2, 18]

private def vertices544 : Vector code544.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code544.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code544.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code544.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code544.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code544.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code544.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code544.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code544.extra 4))⟩]

private def edges544 : List (code544.Vertex × code544.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code544.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code544.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code544.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code544.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code544.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code544.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code544.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code544.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code544.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code544.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code544.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code544.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code544.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code544.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code544.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code544.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 304, 548, 820],
  [16, 288, 305, 547, 820],
  [16, 288, 305, 548, 819],
  [16, 288, 306, 547, 819],
  [16, 289, 305, 547, 819]
]

macro "mostafaReplayScoreK4From0540To0545" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code540 adj540 witness540 scaled540 1 vertices540 edges540 [16, 288, 304, 548, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code541 adj541 witness541 scaled541 2 vertices541 edges541 [16, 288, 305, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code542 adj542 witness542 scaled542 2 vertices542 edges542 [16, 288, 305, 548, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code543 adj543 witness543 scaled543 4 vertices543 edges543 [16, 288, 306, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code544 adj544 witness544 scaled544 4 vertices544 edges544 [16, 289, 305, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0540To0545
