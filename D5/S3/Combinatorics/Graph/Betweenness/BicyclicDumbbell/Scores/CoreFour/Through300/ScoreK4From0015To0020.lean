/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0015To0020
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

namespace ScoreK4From0015To0020

private def code15 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 1, 5].get⟩

private def adj15 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 4, 5], [5, 6, 10], [1, 2], [2, 3], [3, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness15 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled15 : Vector Nat 11 := #v[0, 18, 42, 54, 0, 48, 19, 9, 4, 9, 19]

private def vertices15 : Vector code15.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code15.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code15.extra 4))⟩]

private def edges15 : List (code15.Vertex × code15.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code15.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code15.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code15.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code15.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code15.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code15.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code15.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code15.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inl 3)]

private def code16 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 2, 4].get⟩

private def adj16 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 4, 5], [6, 7, 10], [1, 2], [2, 6], [3, 5], [3, 8], [7, 9], [8, 10], [3, 9]]

private def witness16 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled16 : Vector Nat 11 := #v[0, 9, 21, 25, 0, 24, 25, 7, 1, 1, 7]

private def vertices16 : Vector code16.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code16.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code16.extra 4))⟩]

private def edges16 : List (code16.Vertex × code16.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code16.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code16.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code16.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code16.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code16.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code16.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code16.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inl 3)]

private def code17 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 3, 3].get⟩

private def adj17 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 4, 5], [7, 8, 10], [1, 2], [2, 6], [5, 7], [3, 6], [3, 9], [8, 10], [3, 9]]

private def witness17 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (2, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled17 : Vector Nat 11 := #v[0, 18, 42, 43, 0, 48, 50, 48, 8, 1, 8]

private def vertices17 : Vector code17.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code17.extra 4))⟩]

private def edges17 : List (code17.Vertex × code17.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code17.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code17.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code17.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code17.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code17.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code17.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inl 3)]

private def code18 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 0, 5].get⟩

private def adj18 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 6, 10], [1, 5], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness18 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled18 : Vector Nat 11 := #v[0, 50, 100, 108, 4, 14, 38, 18, 8, 18, 38]

private def vertices18 : Vector code18.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code18.extra 4))⟩]

private def edges18 : List (code18.Vertex × code18.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code18.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inl 3)]

private def code19 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 1, 4].get⟩

private def adj19 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 5, 6], [6, 7, 10], [1, 5], [2, 4], [2, 3], [3, 8], [7, 9], [8, 10], [3, 9]]

private def witness19 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled19 : Vector Nat 11 := #v[0, 25, 50, 50, 2, 7, 50, 14, 2, 2, 14]

private def vertices19 : Vector code19.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code19.extra 4))⟩]

private def edges19 : List (code19.Vertex × code19.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code19.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code19.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code19.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code19.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code19.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code19.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 289, 561, 821],
  [16, 288, 289, 562, 820],
  [16, 288, 289, 563, 819],
  [16, 288, 290, 560, 821],
  [16, 288, 290, 561, 820]
]

macro "mostafaReplayScoreK4From0015To0020" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code15 adj15 witness15 scaled15 2 vertices15 edges15 [16, 288, 289, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code16 adj16 witness16 scaled16 1 vertices16 edges16 [16, 288, 289, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code17 adj17 witness17 scaled17 2 vertices17 edges17 [16, 288, 289, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code18 adj18 witness18 scaled18 4 vertices18 edges18 [16, 288, 290, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code19 adj19 witness19 scaled19 2 vertices19 edges19 [16, 288, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0015To0020
