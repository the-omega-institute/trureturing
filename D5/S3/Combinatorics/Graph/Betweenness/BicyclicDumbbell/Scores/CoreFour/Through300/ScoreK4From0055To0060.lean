/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0055To0060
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

namespace ScoreK4From0055To0060

private def code55 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 1, 4].get⟩

private def adj55 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 7], [7, 8, 11], [1, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness55 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled55 : Vector Nat 12 := #v[0, 17, 32, 29, 2, 1, 7, 30, 8, 1, 1, 8]

private def vertices55 : Vector code55.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code55.extra 4))⟩]

private def edges55 : List (code55.Vertex × code55.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code55.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code55.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code55.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code55.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inl 3)]

private def code56 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 2, 3].get⟩

private def adj56 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 7], [8, 9, 11], [1, 5], [4, 6], [2, 5], [2, 8], [3, 7], [3, 10], [9, 11], [3, 10]]

private def witness56 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled56 : Vector Nat 12 := #v[0, 34, 64, 49, 4, 2, 14, 60, 56, 9, 1, 9]

private def vertices56 : Vector code56.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code56.extra 4))⟩]

private def edges56 : List (code56.Vertex × code56.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code56.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code56.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code56.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inl 3)]

private def code57 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 0, 4].get⟩

private def adj57 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 8, 11], [1, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness57 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled57 : Vector Nat 12 := #v[0, 39, 67, 58, 12, 5, 9, 20, 16, 2, 2, 16]

private def vertices57 : Vector code57.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code57.extra 4))⟩]

private def edges57 : List (code57.Vertex × code57.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code57.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code57.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code57.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code57.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inl 3)]

private def code58 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 1, 3].get⟩

private def adj58 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 7, 8], [8, 9, 11], [1, 5], [4, 6], [5, 7], [2, 6], [2, 3], [3, 10], [9, 11], [3, 10]]

private def witness58 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled58 : Vector Nat 12 := #v[0, 78, 134, 98, 24, 10, 18, 40, 112, 18, 2, 18]

private def vertices58 : Vector code58.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code58.extra 4))⟩]

private def edges58 : List (code58.Vertex × code58.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code58.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code58.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inl 3)]

private def code59 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 0, 3].get⟩

private def adj59 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 9, 11], [1, 5], [4, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [3, 10]]

private def witness59 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled59 : Vector Nat 12 := #v[0, 42, 66, 49, 18, 8, 6, 14, 24, 9, 1, 9]

private def vertices59 : Vector code59.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code59.extra 4))⟩]

private def edges59 : List (code59.Vertex × code59.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code59.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code59.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 291, 561, 820],
  [16, 288, 291, 562, 819],
  [16, 288, 292, 560, 820],
  [16, 288, 292, 561, 819],
  [16, 288, 293, 560, 819]
]

macro "mostafaReplayScoreK4From0055To0060" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code55 adj55 witness55 scaled55 1 vertices55 edges55 [16, 288, 291, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code56 adj56 witness56 scaled56 2 vertices56 edges56 [16, 288, 291, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code57 adj57 witness57 scaled57 2 vertices57 edges57 [16, 288, 292, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code58 adj58 witness58 scaled58 4 vertices58 edges58 [16, 288, 292, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code59 adj59 witness59 scaled59 2 vertices59 edges59 [16, 288, 293, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0055To0060
