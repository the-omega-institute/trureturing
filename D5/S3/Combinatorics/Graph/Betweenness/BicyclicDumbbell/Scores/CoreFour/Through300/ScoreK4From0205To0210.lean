/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0205To0210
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

namespace ScoreK4From0205To0210

private def code205 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 7, 0, 3].get⟩

private def adj205 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 13], [2, 9, 11], [1, 5], [4, 6], [5, 7], [6, 8], [7, 12], [3, 10], [9, 11], [3, 10], [8, 13], [2, 12]]

private def witness205 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]

private def scaled205 : Vector Nat 14 := #v[0, 60, 90, 61, 34, 24, 14, 12, 20, 11, 1, 11, 30, 40]

private def vertices205 : Vector code205.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code205.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code205.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code205.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code205.extra 2))⟩]

private def edges205 : List (code205.Vertex × code205.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code205.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code205.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code205.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code205.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code205.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code205.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code205.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code205.extra 4))⟩, Sum.inl 3)]

private def code206 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 0, 8].get⟩

private def adj206 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 5], [1, 2], [2, 6, 13], [1, 2], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness206 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (4, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (4, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled206 : Vector Nat 14 := #v[0, 25, 73, 20, 92, 20, 42, 32, 22, 12, 12, 22, 32, 42]

private def vertices206 : Vector code206.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code206.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code206.extra 4))⟩]

private def edges206 : List (code206.Vertex × code206.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code206.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code206.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code206.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code206.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code206.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code206.extra 4))⟩, Sum.inl 3)]

private def code207 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 1, 7].get⟩

private def adj207 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [6, 7, 13], [1, 2], [2, 4], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness207 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 4), (8, 4), (6, 2), (7, 2), (4, 2), (7, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled207 : Vector Nat 14 := #v[0, 50, 146, 40, 186, 40, 160, 78, 54, 30, 18, 30, 54, 78]

private def vertices207 : Vector code207.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code207.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code207.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code207.extra 4))⟩]

private def edges207 : List (code207.Vertex × code207.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code207.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code207.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code207.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code207.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code207.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code207.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code207.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code207.extra 4))⟩, Sum.inl 3)]

private def code208 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 2, 6].get⟩

private def adj208 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [7, 8, 13], [1, 2], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness208 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (3, 1), (7, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (3, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled208 : Vector Nat 14 := #v[0, 25, 73, 20, 90, 20, 80, 84, 34, 20, 6, 6, 20, 34]

private def vertices208 : Vector code208.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code208.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code208.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code208.extra 4))⟩]

private def edges208 : List (code208.Vertex × code208.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code208.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code208.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code208.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code208.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code208.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code208.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code208.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code208.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code208.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code208.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code208.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code208.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code208.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code208.extra 4))⟩, Sum.inl 3)]

private def code209 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 3, 5].get⟩

private def adj209 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [8, 9, 13], [1, 2], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness209 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 4), (9, 4), (7, 2), (8, 2), (3, 2), (8, 2), (6, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled209 : Vector Nat 14 := #v[0, 50, 146, 40, 168, 40, 160, 168, 168, 56, 24, 8, 24, 56]

private def vertices209 : Vector code209.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code209.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code209.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code209.extra 4))⟩]

private def edges209 : List (code209.Vertex × code209.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code209.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code209.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code209.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code209.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code209.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code209.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code209.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code209.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code209.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code209.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code209.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code209.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code209.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code209.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 295, 560, 819],
  [16, 289, 289, 560, 824],
  [16, 289, 289, 561, 823],
  [16, 289, 289, 562, 822],
  [16, 289, 289, 563, 821]
]

macro "mostafaReplayScoreK4From0205To0210" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code205 adj205 witness205 scaled205 2 vertices205 edges205 [16, 288, 295, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code206 adj206 witness206 scaled206 2 vertices206 edges206 [16, 289, 289, 560, 824]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code207 adj207 witness207 scaled207 4 vertices207 edges207 [16, 289, 289, 561, 823]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code208 adj208 witness208 scaled208 2 vertices208 edges208 [16, 289, 289, 562, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code209 adj209 witness209 scaled209 4 vertices209 edges209 [16, 289, 289, 563, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0205To0210
