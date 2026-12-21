/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0030To0035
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

namespace ScoreK4From0030To0035

private def code30 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 0, 3].get⟩

private def adj30 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [4, 5, 7], [1, 5], [2, 8, 10], [2, 3], [1, 7], [2, 6], [4, 9], [8, 10], [4, 9]]

private def witness30 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 4), (6, 4), (3, 2), (5, 2), (2, 2), (4, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled30 : Vector Nat 11 := #v[0, 44, 104, 30, 86, 42, 30, 42, 16, 2, 16]

private def vertices30 : Vector code30.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code30.extra 4))⟩]

private def edges30 : List (code30.Vertex × code30.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code30.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code30.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code30.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code30.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code30.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inl 3)]

private def code31 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 0, 5].get⟩

private def adj31 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 5], [3, 6, 10], [2, 3], [4, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness31 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled31 : Vector Nat 11 := #v[0, 18, 32, 48, 54, 0, 19, 9, 4, 9, 19]

private def vertices31 : Vector code31.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code31.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code31.extra 4))⟩]

private def edges31 : List (code31.Vertex × code31.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code31.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code31.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inl 3)]

private def code32 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 1, 4].get⟩

private def adj32 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [6, 7, 10], [2, 3], [3, 4], [4, 8], [7, 9], [8, 10], [4, 9]]

private def witness32 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled32 : Vector Nat 11 := #v[0, 9, 16, 24, 25, 0, 25, 7, 1, 1, 7]

private def vertices32 : Vector code32.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code32.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code32.extra 4))⟩]

private def edges32 : List (code32.Vertex × code32.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code32.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code32.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code32.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code32.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code32.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code32.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inl 3)]

private def code33 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 2, 3].get⟩

private def adj33 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [7, 8, 10], [2, 3], [3, 7], [4, 6], [4, 9], [8, 10], [4, 9]]

private def witness33 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled33 : Vector Nat 11 := #v[0, 18, 32, 48, 43, 0, 50, 48, 8, 1, 8]

private def vertices33 : Vector code33.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code33.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code33.extra 4))⟩]

private def edges33 : List (code33.Vertex × code33.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code33.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code33.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code33.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code33.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inl 3)]

private def code34 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 0, 4].get⟩

private def adj34 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 7, 10], [2, 6], [3, 5], [4, 8], [7, 9], [8, 10], [4, 9]]

private def witness34 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled34 : Vector Nat 11 := #v[0, 18, 38, 53, 50, 3, 6, 14, 2, 2, 14]

private def vertices34 : Vector code34.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code34.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code34.extra 4))⟩]

private def edges34 : List (code34.Vertex × code34.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code34.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code34.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 290, 290, 560, 819],
  [17, 288, 289, 560, 821],
  [17, 288, 289, 561, 820],
  [17, 288, 289, 562, 819],
  [17, 288, 290, 560, 820]
]

macro "mostafaReplayScoreK4From0030To0035" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code30 adj30 witness30 scaled30 4 vertices30 edges30 [16, 290, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code31 adj31 witness31 scaled31 2 vertices31 edges31 [17, 288, 289, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code32 adj32 witness32 scaled32 1 vertices32 edges32 [17, 288, 289, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code33 adj33 witness33 scaled33 2 vertices33 edges33 [17, 288, 289, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code34 adj34 witness34 scaled34 2 vertices34 edges34 [17, 288, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0030To0035
