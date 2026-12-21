/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0090To0095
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

namespace ScoreK4From0090To0095

private def code90 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 0, 5].get⟩

private def adj90 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 6], [4, 7, 11], [2, 4], [5, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness90 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled90 : Vector Nat 12 := #v[0, 20, 48, 36, 60, 64, 0, 22, 10, 4, 10, 22]

private def vertices90 : Vector code90.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code90.extra 4))⟩]

private def edges90 : List (code90.Vertex × code90.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code90.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inl 3)]

private def code91 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 1, 4].get⟩

private def adj91 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 6, 7], [7, 8, 11], [2, 4], [4, 5], [5, 9], [8, 10], [9, 11], [5, 10]]

private def witness91 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled91 : Vector Nat 12 := #v[0, 10, 24, 18, 30, 29, 0, 30, 8, 1, 1, 8]

private def vertices91 : Vector code91.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code91.extra 4))⟩]

private def edges91 : List (code91.Vertex × code91.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code91.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inl 3)]

private def code92 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 2, 3].get⟩

private def adj92 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 6, 7], [8, 9, 11], [2, 4], [4, 8], [5, 7], [5, 10], [9, 11], [5, 10]]

private def witness92 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled92 : Vector Nat 12 := #v[0, 20, 48, 36, 60, 49, 0, 60, 56, 9, 1, 9]

private def vertices92 : Vector code92.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code92.extra 4))⟩]

private def edges92 : List (code92.Vertex × code92.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code92.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code92.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inl 3)]

private def code93 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 0, 4].get⟩

private def adj93 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 8, 11], [2, 7], [4, 6], [5, 9], [8, 10], [9, 11], [5, 10]]

private def witness93 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled93 : Vector Nat 12 := #v[0, 20, 54, 36, 64, 58, 4, 6, 16, 2, 2, 16]

private def vertices93 : Vector code93.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code93.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code93.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code93.extra 4))⟩]

private def edges93 : List (code93.Vertex × code93.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code93.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code93.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code93.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code93.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code93.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inl 3)]

private def code94 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 1, 3].get⟩

private def adj94 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [8, 9, 11], [2, 7], [4, 6], [4, 5], [5, 10], [9, 11], [5, 10]]

private def witness94 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 2), (6, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled94 : Vector Nat 12 := #v[0, 40, 108, 72, 128, 98, 8, 12, 112, 18, 2, 18]

private def vertices94 : Vector code94.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code94.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code94.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code94.extra 4))⟩]

private def edges94 : List (code94.Vertex × code94.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code94.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code94.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code94.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code94.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code94.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code94.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code94.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 288, 289, 560, 821],
  [18, 288, 289, 561, 820],
  [18, 288, 289, 562, 819],
  [18, 288, 290, 560, 820],
  [18, 288, 290, 561, 819]
]

macro "mostafaReplayScoreK4From0090To0095" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code90 adj90 witness90 scaled90 2 vertices90 edges90 [18, 288, 289, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code91 adj91 witness91 scaled91 1 vertices91 edges91 [18, 288, 289, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code92 adj92 witness92 scaled92 2 vertices92 edges92 [18, 288, 289, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code93 adj93 witness93 scaled93 2 vertices93 edges93 [18, 288, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code94 adj94 witness94 scaled94 4 vertices94 edges94 [18, 288, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0090To0095
