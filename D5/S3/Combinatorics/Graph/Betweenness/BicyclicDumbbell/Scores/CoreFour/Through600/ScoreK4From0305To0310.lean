/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0305To0310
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

namespace ScoreK4From0305To0310

private def code305 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 4, 0, 3].get⟩

private def adj305 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 10], [4, 11, 13], [2, 3], [2, 8], [7, 9], [8, 10], [4, 9], [5, 12], [11, 13], [5, 12]]

private def witness305 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (2, 2), (5, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled305 : Vector Nat 14 := #v[0, 48, 176, 88, 176, 122, 120, 40, 16, 16, 40, 22, 2, 22]

private def vertices305 : Vector code305.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code305.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code305.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code305.extra 4))⟩]

private def edges305 : List (code305.Vertex × code305.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code305.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code305.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code305.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code305.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code305.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code305.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code305.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code305.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code305.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code305.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code305.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code305.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code305.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code305.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code305.extra 4))⟩, Sum.inl 3)]

private def code306 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 0, 5].get⟩

private def adj306 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 8], [2, 4], [4, 9, 13], [2, 3], [2, 4], [6, 10], [9, 11], [10, 12], [11, 13], [6, 12]]

private def witness306 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (7, 2), (3, 1), (5, 1), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (6, 2), (2, 1), (4, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (5, 2), (1, 1), (3, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (2, 1), (6, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 4), (9, 4), (6, 4), (8, 4), (4, 2), (5, 2), (3, 2), (7, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (2, 1), (6, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled306 : Vector Nat 14 := #v[0, 48, 146, 88, 170, 70, 168, 120, 70, 56, 24, 8, 24, 56]

private def vertices306 : Vector code306.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code306.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code306.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code306.extra 4))⟩]

private def edges306 : List (code306.Vertex × code306.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code306.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code306.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code306.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code306.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code306.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code306.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code306.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code306.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code306.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code306.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code306.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code306.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code306.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code306.extra 4))⟩, Sum.inl 3)]

private def code307 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 1, 4].get⟩

private def adj307 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 8, 9], [2, 4], [9, 10, 13], [2, 3], [2, 4], [4, 6], [6, 11], [10, 12], [11, 13], [6, 12]]

private def witness307 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (8, 2), (3, 1), (5, 1), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (7, 2), (2, 1), (4, 1), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 2), (1, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (6, 2), (1, 1), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (0, 1), (5, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (3, 1), (2, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (1, 1), (6, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (2, 1), (7, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (2, 1), (7, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (1, 1), (6, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled307 : Vector Nat 14 := #v[0, 24, 73, 44, 85, 35, 74, 60, 35, 80, 20, 2, 2, 20]

private def vertices307 : Vector code307.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code307.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code307.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code307.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code307.extra 4))⟩]

private def edges307 : List (code307.Vertex × code307.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code307.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code307.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code307.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code307.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code307.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code307.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code307.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code307.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code307.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code307.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code307.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code307.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code307.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code307.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code307.extra 4))⟩, Sum.inl 3)]

private def code308 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 1, 2, 3].get⟩

private def adj308 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 8, 9], [2, 4], [10, 11, 13], [2, 3], [2, 4], [4, 10], [6, 9], [6, 12], [11, 13], [6, 12]]

private def witness308 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (9, 2), (3, 1), (5, 1), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (8, 2), (2, 1), (4, 1), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (5, 2), (1, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (7, 2), (1, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 1), (3, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (0, 1), (6, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (6, 2), (0, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (4, 1), (2, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (1, 1), (7, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (7, 4), (9, 4), (5, 2), (6, 2), (2, 2), (8, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (4, 1), (5, 1), (1, 1), (7, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled308 : Vector Nat 14 := #v[0, 48, 146, 88, 170, 70, 122, 120, 70, 160, 144, 22, 2, 22]

private def vertices308 : Vector code308.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code308.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code308.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code308.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code308.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code308.extra 4))⟩]

private def edges308 : List (code308.Vertex × code308.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code308.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code308.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code308.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code308.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code308.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code308.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code308.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code308.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code308.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code308.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code308.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code308.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code308.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code308.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code308.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code308.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code308.extra 4))⟩, Sum.inl 3)]

private def code309 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 1, 2, 0, 4].get⟩

private def adj309 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 10, 13], [2, 3], [2, 9], [4, 8], [6, 11], [10, 12], [11, 13], [6, 12]]

private def witness309 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (2, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (2, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled309 : Vector Nat 14 := #v[0, 12, 37, 22, 41, 30, 37, 30, 5, 6, 10, 1, 1, 10]

private def vertices309 : Vector code309.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code309.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code309.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code309.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code309.extra 4))⟩]

private def edges309 : List (code309.Vertex × code309.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code309.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code309.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code309.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code309.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code309.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code309.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code309.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code309.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code309.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code309.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code309.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code309.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code309.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code309.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code309.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [19, 288, 292, 560, 819],
  [19, 289, 289, 560, 821],
  [19, 289, 289, 561, 820],
  [19, 289, 289, 562, 819],
  [19, 289, 290, 560, 820]
]

macro "mostafaReplayScoreK4From0305To0310" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code305 adj305 witness305 scaled305 4 vertices305 edges305 [19, 288, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code306 adj306 witness306 scaled306 4 vertices306 edges306 [19, 289, 289, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code307 adj307 witness307 scaled307 2 vertices307 edges307 [19, 289, 289, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code308 adj308 witness308 scaled308 4 vertices308 edges308 [19, 289, 289, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code309 adj309 witness309 scaled309 1 vertices309 edges309 [19, 289, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0305To0310
