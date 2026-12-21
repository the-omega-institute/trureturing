/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0255To0260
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

namespace ScoreK4From0255To0260

private def code255 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 0, 7].get⟩

private def adj255 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 6], [2, 3], [3, 7, 13], [2, 3], [5, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness255 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 4), (8, 4), (7, 4), (5, 2), (6, 2), (4, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled255 : Vector Nat 14 := #v[0, 48, 90, 162, 54, 186, 54, 78, 54, 30, 18, 30, 54, 78]

private def vertices255 : Vector code255.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code255.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code255.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code255.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code255.extra 4))⟩]

private def edges255 : List (code255.Vertex × code255.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code255.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code255.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code255.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code255.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code255.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code255.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code255.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code255.extra 4))⟩, Sum.inl 3)]

private def code256 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 1, 6].get⟩

private def adj256 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [7, 8, 13], [2, 3], [3, 5], [5, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness256 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled256 : Vector Nat 14 := #v[0, 24, 45, 81, 27, 90, 27, 84, 34, 20, 6, 6, 20, 34]

private def vertices256 : Vector code256.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code256.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code256.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code256.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code256.extra 4))⟩]

private def edges256 : List (code256.Vertex × code256.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code256.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code256.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code256.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code256.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code256.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code256.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code256.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code256.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code256.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code256.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code256.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code256.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code256.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code256.extra 4))⟩, Sum.inl 3)]

private def code257 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 2, 5].get⟩

private def adj257 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [8, 9, 13], [2, 3], [3, 8], [5, 7], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness257 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (7, 2), (3, 1), (5, 2), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 4), (9, 4), (8, 4), (6, 2), (7, 2), (3, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled257 : Vector Nat 14 := #v[0, 48, 90, 162, 54, 168, 54, 168, 168, 56, 24, 8, 24, 56]

private def vertices257 : Vector code257.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code257.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code257.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code257.extra 4))⟩]

private def edges257 : List (code257.Vertex × code257.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code257.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code257.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code257.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code257.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code257.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code257.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code257.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code257.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code257.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code257.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code257.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code257.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code257.extra 4))⟩, Sum.inl 3)]

private def code258 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 3, 4].get⟩

private def adj258 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [9, 10, 13], [2, 3], [3, 8], [7, 9], [5, 8], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness258 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (8, 2), (3, 1), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled258 : Vector Nat 14 := #v[0, 24, 45, 81, 27, 74, 27, 84, 84, 80, 20, 2, 2, 20]

private def vertices258 : Vector code258.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code258.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code258.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code258.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code258.extra 4))⟩]

private def edges258 : List (code258.Vertex × code258.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code258.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code258.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code258.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code258.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code258.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code258.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code258.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code258.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code258.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code258.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code258.extra 4))⟩, Sum.inl 3)]

private def code259 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 4, 3].get⟩

private def adj259 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [10, 11, 13], [2, 3], [3, 8], [7, 9], [8, 10], [5, 9], [5, 12], [11, 13], [5, 12]]

private def witness259 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (9, 2), (3, 1), (5, 2), (6, 2), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (8, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (7, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(9, 2), (8, 2), (7, 2), (5, 1), (6, 1), (0, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (9, 4), (7, 2), (8, 2), (2, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled259 : Vector Nat 14 := #v[0, 48, 90, 162, 54, 122, 54, 168, 168, 160, 144, 22, 2, 22]

private def vertices259 : Vector code259.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code259.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code259.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code259.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code259.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code259.extra 4))⟩]

private def edges259 : List (code259.Vertex × code259.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code259.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code259.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code259.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code259.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code259.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code259.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code259.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code259.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code259.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code259.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code259.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 289, 289, 560, 823],
  [17, 289, 289, 561, 822],
  [17, 289, 289, 562, 821],
  [17, 289, 289, 563, 820],
  [17, 289, 289, 564, 819]
]

macro "mostafaReplayScoreK4From0255To0260" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code255 adj255 witness255 scaled255 4 vertices255 edges255 [17, 289, 289, 560, 823]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code256 adj256 witness256 scaled256 2 vertices256 edges256 [17, 289, 289, 561, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code257 adj257 witness257 scaled257 4 vertices257 edges257 [17, 289, 289, 562, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code258 adj258 witness258 scaled258 2 vertices258 edges258 [17, 289, 289, 563, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code259 adj259 witness259 scaled259 4 vertices259 edges259 [17, 289, 289, 564, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0255To0260
