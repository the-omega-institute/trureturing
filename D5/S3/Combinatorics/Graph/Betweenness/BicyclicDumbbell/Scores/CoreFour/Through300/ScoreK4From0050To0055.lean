/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0050To0055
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

namespace ScoreK4From0050To0055

private def code50 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 0, 6].get⟩

private def adj50 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 6, 11], [1, 5], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness50 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled50 : Vector Nat 12 := #v[0, 28, 58, 66, 2, 8, 26, 16, 6, 6, 16, 26]

private def vertices50 : Vector code50.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code50.extra 4))⟩]

private def edges50 : List (code50.Vertex × code50.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inl 3)]

private def code51 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 1, 5].get⟩

private def adj51 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 6], [6, 7, 11], [1, 5], [2, 4], [2, 3], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness51 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (7, 4), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled51 : Vector Nat 12 := #v[0, 56, 116, 128, 4, 16, 120, 44, 20, 8, 20, 44]

private def vertices51 : Vector code51.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code51.extra 4))⟩]

private def edges51 : List (code51.Vertex × code51.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code51.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inl 3)]

private def code52 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 2, 4].get⟩

private def adj52 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 6], [7, 8, 11], [1, 5], [2, 4], [2, 7], [3, 6], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness52 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled52 : Vector Nat 12 := #v[0, 28, 58, 58, 2, 8, 60, 60, 16, 2, 2, 16]

private def vertices52 : Vector code52.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code52.extra 4))⟩]

private def edges52 : List (code52.Vertex × code52.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inl 3)]

private def code53 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 3, 3].get⟩

private def adj53 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 6], [8, 9, 11], [1, 5], [2, 4], [2, 7], [6, 8], [3, 7], [3, 10], [9, 11], [3, 10]]

private def witness53 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(3, 2), (2, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (2, 2), (8, 4), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled53 : Vector Nat 12 := #v[0, 56, 116, 98, 4, 16, 120, 120, 112, 18, 2, 18]

private def vertices53 : Vector code53.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code53.extra 4))⟩]

private def edges53 : List (code53.Vertex × code53.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code53.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code53.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code53.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code53.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inl 3)]

private def code54 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 0, 5].get⟩

private def adj54 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 7, 11], [1, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness54 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled54 : Vector Nat 12 := #v[0, 34, 64, 64, 4, 2, 14, 22, 10, 4, 10, 22]

private def vertices54 : Vector code54.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code54.extra 4))⟩]

private def edges54 : List (code54.Vertex × code54.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 290, 560, 822],
  [16, 288, 290, 561, 821],
  [16, 288, 290, 562, 820],
  [16, 288, 290, 563, 819],
  [16, 288, 291, 560, 821]
]

macro "mostafaReplayScoreK4From0050To0055" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code50 adj50 witness50 scaled50 2 vertices50 edges50 [16, 288, 290, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code51 adj51 witness51 scaled51 4 vertices51 edges51 [16, 288, 290, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code52 adj52 witness52 scaled52 2 vertices52 edges52 [16, 288, 290, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code53 adj53 witness53 scaled53 4 vertices53 edges53 [16, 288, 290, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code54 adj54 witness54 scaled54 2 vertices54 edges54 [16, 288, 291, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0050To0055
