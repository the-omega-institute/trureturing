/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0300To0305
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

namespace ScoreK4From0300To0305

private def code300 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 0, 5].get⟩

private def adj300 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 9, 13], [2, 3], [2, 8], [4, 7], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness300 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 2), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (3, 2), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 2), (3, 2), (6, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled300 : Vector Nat 14 := #v[0, 48, 158, 88, 178, 168, 120, 10, 14, 56, 24, 8, 24, 56]

private def vertices300 : Vector code300.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code300.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code300.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code300.extra 4))⟩]

private def edges300 : List (code300.Vertex × code300.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code300.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code300.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code300.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code300.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code300.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code300.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code300.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code300.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code300.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code300.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code300.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code300.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code300.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code300.extra 4))⟩, Sum.inl 3)]

private def code301 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 1, 4].get⟩

private def adj301 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [9, 10, 13], [2, 3], [2, 8], [4, 7], [4, 5], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness301 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 2), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (4, 2), (2, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 1), (3, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (2, 1), (6, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (2, 1), (6, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled301 : Vector Nat 14 := #v[0, 24, 79, 44, 89, 74, 60, 5, 7, 80, 20, 2, 2, 20]

private def vertices301 : Vector code301.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code301.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code301.extra 4))⟩]

private def edges301 : List (code301.Vertex × code301.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code301.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code301.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code301.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code301.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code301.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code301.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code301.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code301.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code301.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code301.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code301.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code301.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code301.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code301.extra 4))⟩, Sum.inl 3)]

private def code302 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 2, 2, 3].get⟩

private def adj302 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [10, 11, 13], [2, 3], [2, 8], [4, 7], [4, 10], [5, 9], [5, 12], [11, 13], [5, 12]]

private def witness302 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (8, 1), (3, 1), (5, 1), (6, 2), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (7, 1), (2, 1), (4, 1), (5, 2), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (6, 1), (1, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (0, 1), (5, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (5, 1), (0, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (5, 2), (2, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (4, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (1, 1), (6, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (6, 2), (8, 2), (5, 2), (2, 2), (7, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (1, 1), (6, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled302 : Vector Nat 14 := #v[0, 48, 158, 88, 178, 122, 120, 10, 14, 160, 144, 22, 2, 22]

private def vertices302 : Vector code302.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code302.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code302.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code302.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code302.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code302.extra 4))⟩]

private def edges302 : List (code302.Vertex × code302.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code302.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code302.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code302.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code302.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code302.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code302.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code302.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code302.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code302.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code302.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code302.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code302.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code302.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code302.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code302.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code302.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code302.extra 4))⟩, Sum.inl 3)]

private def code303 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 3, 0, 4].get⟩

private def adj303 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 10, 13], [2, 3], [2, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness303 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled303 : Vector Nat 14 := #v[0, 12, 42, 22, 45, 37, 30, 5, 1, 6, 10, 1, 1, 10]

private def vertices303 : Vector code303.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code303.extra 4))⟩]

private def edges303 : List (code303.Vertex × code303.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code303.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code303.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code303.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code303.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code303.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code303.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code303.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code303.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code303.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code303.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code303.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code303.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code303.extra 4))⟩, Sum.inl 3)]

private def code304 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 3, 1, 3].get⟩

private def adj304 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 10], [10, 11, 13], [2, 3], [2, 8], [7, 9], [4, 8], [4, 5], [5, 12], [11, 13], [5, 12]]

private def witness304 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 2), (2, 2), (6, 2), (6, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled304 : Vector Nat 14 := #v[0, 24, 84, 44, 90, 61, 60, 10, 2, 12, 72, 11, 1, 11]

private def vertices304 : Vector code304.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code304.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code304.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code304.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code304.extra 4))⟩]

private def edges304 : List (code304.Vertex × code304.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code304.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code304.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code304.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code304.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code304.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code304.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code304.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code304.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code304.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code304.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code304.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code304.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code304.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code304.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code304.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code304.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [19, 288, 290, 560, 821],
  [19, 288, 290, 561, 820],
  [19, 288, 290, 562, 819],
  [19, 288, 291, 560, 820],
  [19, 288, 291, 561, 819]
]

macro "mostafaReplayScoreK4From0300To0305" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code300 adj300 witness300 scaled300 4 vertices300 edges300 [19, 288, 290, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code301 adj301 witness301 scaled301 2 vertices301 edges301 [19, 288, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code302 adj302 witness302 scaled302 4 vertices302 edges302 [19, 288, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code303 adj303 witness303 scaled303 1 vertices303 edges303 [19, 288, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code304 adj304 witness304 scaled304 2 vertices304 edges304 [19, 288, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0300To0305
