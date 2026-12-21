/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0060To0065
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

namespace ScoreK4From0060To0065

private def code60 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 0, 6].get⟩

private def adj60 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 5], [1, 2], [2, 6, 11], [1, 2], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness60 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled60 : Vector Nat 12 := #v[0, 21, 57, 16, 66, 16, 26, 16, 6, 6, 16, 26]

private def vertices60 : Vector code60.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code60.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code60.extra 4))⟩]

private def edges60 : List (code60.Vertex × code60.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code60.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code60.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inl 3)]

private def code61 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 1, 5].get⟩

private def adj61 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [6, 7, 11], [1, 2], [2, 4], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness61 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 4), (7, 4), (5, 2), (6, 2), (3, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled61 : Vector Nat 12 := #v[0, 42, 114, 32, 128, 32, 120, 44, 20, 8, 20, 44]

private def vertices61 : Vector code61.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code61.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code61.extra 4))⟩]

private def edges61 : List (code61.Vertex × code61.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code61.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code61.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code61.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code61.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code61.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code61.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code61.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inl 3)]

private def code62 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 2, 4].get⟩

private def adj62 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [7, 8, 11], [1, 2], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness62 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled62 : Vector Nat 12 := #v[0, 21, 57, 16, 58, 16, 60, 60, 16, 2, 2, 16]

private def vertices62 : Vector code62.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code62.extra 4))⟩]

private def edges62 : List (code62.Vertex × code62.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code62.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code62.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code62.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code62.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code62.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inl 3)]

private def code63 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 3, 3].get⟩

private def adj63 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [8, 9, 11], [1, 2], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [4, 10]]

private def witness63 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (6, 2), (7, 2), (2, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled63 : Vector Nat 12 := #v[0, 42, 114, 32, 98, 32, 120, 120, 112, 18, 2, 18]

private def vertices63 : Vector code63.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code63.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code63.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code63.extra 4))⟩]

private def edges63 : List (code63.Vertex × code63.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code63.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code63.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code63.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code63.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code63.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code63.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code63.extra 4))⟩, Sum.inl 3)]

private def code64 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 0, 5].get⟩

private def adj64 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 7, 11], [1, 6], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness64 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled64 : Vector Nat 12 := #v[0, 22, 62, 28, 64, 4, 14, 22, 10, 4, 10, 22]

private def vertices64 : Vector code64.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code64.extra 4))⟩]

private def edges64 : List (code64.Vertex × code64.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code64.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code64.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code64.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code64.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code64.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 289, 560, 822],
  [16, 289, 289, 561, 821],
  [16, 289, 289, 562, 820],
  [16, 289, 289, 563, 819],
  [16, 289, 290, 560, 821]
]

macro "mostafaReplayScoreK4From0060To0065" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code60 adj60 witness60 scaled60 2 vertices60 edges60 [16, 289, 289, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code61 adj61 witness61 scaled61 4 vertices61 edges61 [16, 289, 289, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code62 adj62 witness62 scaled62 2 vertices62 edges62 [16, 289, 289, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code63 adj63 witness63 scaled63 4 vertices63 edges63 [16, 289, 289, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code64 adj64 witness64 scaled64 2 vertices64 edges64 [16, 289, 290, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0060To0065
