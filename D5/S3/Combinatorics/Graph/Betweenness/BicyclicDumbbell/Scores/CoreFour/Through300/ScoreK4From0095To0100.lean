/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0095To0100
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

namespace ScoreK4From0095To0100

private def code95 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 3, 0, 3].get⟩

private def adj95 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 9, 11], [2, 7], [6, 8], [4, 7], [5, 10], [9, 11], [5, 10]]

private def witness95 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled95 : Vector Nat 12 := #v[0, 20, 58, 36, 64, 49, 8, 2, 10, 9, 1, 9]

private def vertices95 : Vector code95.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code95.extra 4))⟩]

private def edges95 : List (code95.Vertex × code95.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code95.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code95.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code95.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code95.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code95.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code95.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code95.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code95.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code95.extra 4))⟩, Sum.inl 3)]

private def code96 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 0, 4].get⟩

private def adj96 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 7], [2, 4], [4, 8, 11], [2, 4], [6, 9], [8, 10], [9, 11], [6, 10]]

private def witness96 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 2), (4, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled96 : Vector Nat 12 := #v[0, 20, 49, 36, 61, 24, 58, 24, 16, 2, 2, 16]

private def vertices96 : Vector code96.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code96.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code96.extra 4))⟩]

private def edges96 : List (code96.Vertex × code96.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code96.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code96.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code96.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inl 3)]

private def code97 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 1, 3].get⟩

private def adj97 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 7, 8], [2, 4], [8, 9, 11], [2, 4], [4, 6], [6, 10], [9, 11], [6, 10]]

private def witness97 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (7, 2), (4, 1), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (6, 4), (7, 4), (4, 2), (5, 2), (2, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled97 : Vector Nat 12 := #v[0, 40, 98, 72, 122, 48, 98, 48, 112, 18, 2, 18]

private def vertices97 : Vector code97.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code97.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code97.extra 4))⟩]

private def edges97 : List (code97.Vertex × code97.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code97.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code97.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code97.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code97.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code97.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code97.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code97.extra 4))⟩, Sum.inl 3)]

private def code98 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 2, 0, 3].get⟩

private def adj98 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 9, 11], [2, 8], [4, 7], [6, 10], [9, 11], [6, 10]]

private def witness98 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (4, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled98 : Vector Nat 12 := #v[0, 20, 50, 36, 58, 40, 49, 8, 10, 9, 1, 9]

private def vertices98 : Vector code98.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code98.extra 4))⟩]

private def edges98 : List (code98.Vertex × code98.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code98.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code98.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code98.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code98.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inl 3)]

private def code99 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 1, 0, 4].get⟩

private def adj99 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 7], [4, 8, 11], [2, 3], [2, 4], [5, 9], [8, 10], [9, 11], [5, 10]]

private def witness99 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled99 : Vector Nat 12 := #v[0, 10, 28, 18, 30, 29, 24, 0, 8, 1, 1, 8]

private def vertices99 : Vector code99.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code99.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code99.extra 4))⟩]

private def edges99 : List (code99.Vertex × code99.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code99.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code99.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code99.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code99.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code99.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code99.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code99.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code99.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code99.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 288, 291, 560, 819],
  [18, 289, 289, 560, 820],
  [18, 289, 289, 561, 819],
  [18, 289, 290, 560, 819],
  [19, 288, 289, 560, 820]
]

macro "mostafaReplayScoreK4From0095To0100" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code95 adj95 witness95 scaled95 2 vertices95 edges95 [18, 288, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code96 adj96 witness96 scaled96 2 vertices96 edges96 [18, 289, 289, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code97 adj97 witness97 scaled97 4 vertices97 edges97 [18, 289, 289, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code98 adj98 witness98 scaled98 2 vertices98 edges98 [18, 289, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code99 adj99 witness99 scaled99 1 vertices99 edges99 [19, 288, 289, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0095To0100
