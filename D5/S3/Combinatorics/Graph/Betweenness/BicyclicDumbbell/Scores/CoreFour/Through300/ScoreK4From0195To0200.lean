/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0195To0200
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

namespace ScoreK4From0195To0200

private def code195 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 4, 3].get⟩

private def adj195 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 7], [10, 11, 13], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [8, 10], [3, 9], [3, 12], [11, 13], [3, 12]]

private def witness195 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (0, 1), (7, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (7, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (2, 1), (7, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (2, 2), (9, 2), (9, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled195 : Vector Nat 14 := #v[0, 42, 84, 61, 4, 2, 18, 84, 84, 80, 72, 11, 1, 11]

private def vertices195 : Vector code195.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code195.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code195.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code195.extra 4))⟩]

private def edges195 : List (code195.Vertex × code195.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code195.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code195.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code195.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code195.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code195.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code195.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code195.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code195.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code195.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code195.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code195.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code195.extra 4))⟩, Sum.inl 3)]

private def code196 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 0, 6].get⟩

private def adj196 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 8, 13], [1, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness196 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled196 : Vector Nat 14 := #v[0, 49, 91, 90, 14, 5, 11, 26, 34, 20, 6, 6, 20, 34]

private def vertices196 : Vector code196.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code196.extra 4))⟩]

private def edges196 : List (code196.Vertex × code196.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code196.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code196.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code196.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code196.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code196.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code196.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code196.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code196.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code196.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code196.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code196.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code196.extra 4))⟩, Sum.inl 3)]

private def code197 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 1, 5].get⟩

private def adj197 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 8], [8, 9, 13], [1, 5], [4, 6], [5, 7], [2, 6], [2, 3], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness197 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (7, 2), (8, 4), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled197 : Vector Nat 14 := #v[0, 98, 182, 168, 28, 10, 22, 52, 168, 56, 24, 8, 24, 56]

private def vertices197 : Vector code197.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code197.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code197.extra 4))⟩]

private def edges197 : List (code197.Vertex × code197.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code197.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code197.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code197.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code197.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code197.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code197.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code197.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code197.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code197.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code197.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code197.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code197.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code197.extra 4))⟩, Sum.inl 3)]

private def code198 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 2, 4].get⟩

private def adj198 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 8], [9, 10, 13], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [3, 8], [3, 11], [10, 12], [11, 13], [3, 12]]

private def witness198 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 2), (3, 2), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled198 : Vector Nat 14 := #v[0, 49, 91, 74, 14, 5, 11, 26, 84, 80, 20, 2, 2, 20]

private def vertices198 : Vector code198.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code198.extra 4))⟩]

private def edges198 : List (code198.Vertex × code198.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code198.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code198.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code198.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code198.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code198.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code198.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code198.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code198.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code198.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code198.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code198.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code198.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code198.extra 4))⟩, Sum.inl 3)]

private def code199 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 3, 3].get⟩

private def adj199 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 8], [10, 11, 13], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [8, 10], [3, 9], [3, 12], [11, 13], [3, 12]]

private def witness199 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (3, 2), (7, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(4, 2), (3, 2), (2, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (2, 2), (8, 2), (9, 4), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled199 : Vector Nat 14 := #v[0, 98, 182, 122, 28, 10, 22, 52, 168, 160, 144, 22, 2, 22]

private def vertices199 : Vector code199.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code199.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code199.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code199.extra 4))⟩]

private def edges199 : List (code199.Vertex × code199.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code199.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code199.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code199.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code199.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code199.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code199.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code199.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code199.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code199.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code199.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code199.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code199.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code199.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code199.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code199.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 291, 564, 819],
  [16, 288, 292, 560, 822],
  [16, 288, 292, 561, 821],
  [16, 288, 292, 562, 820],
  [16, 288, 292, 563, 819]
]

macro "mostafaReplayScoreK4From0195To0200" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code195 adj195 witness195 scaled195 2 vertices195 edges195 [16, 288, 291, 564, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code196 adj196 witness196 scaled196 2 vertices196 edges196 [16, 288, 292, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code197 adj197 witness197 scaled197 4 vertices197 edges197 [16, 288, 292, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code198 adj198 witness198 scaled198 2 vertices198 edges198 [16, 288, 292, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code199 adj199 witness199 scaled199 4 vertices199 edges199 [16, 288, 292, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0195To0200
