/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0585To0590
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

namespace ScoreK4From0585To0590

private def code585 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 2, 2, 3, 3].get⟩

private def adj585 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 8, 10], [1, 5], [7, 11, 13], [2, 3], [1, 7], [4, 6], [2, 9], [8, 10], [2, 9], [4, 12], [11, 13], [4, 12]]

private def witness585 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (6, 1), (1, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (6, 1), (4, 1), (0, 1), (5, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (7, 1), (2, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (8, 1), (9, 2), (8, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (8, 2), (3, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (9, 2), (10, 4), (9, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (7, 1), (2, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (7, 1), (5, 1), (1, 1), (6, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (8, 2), (6, 2), (2, 2), (7, 2), (4, 2), (3, 2), (9, 2), (10, 4), (9, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (7, 1), (5, 1), (1, 1), (6, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled585 : Vector Nat 14 := #v[0, 192, 122, 160, 122, 144, 160, 144, 22, 2, 22, 22, 2, 22]

private def vertices585 : Vector code585.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code585.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code585.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code585.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code585.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code585.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code585.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code585.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code585.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code585.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code585.extra 4))⟩]

private def edges585 : List (code585.Vertex × code585.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code585.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code585.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code585.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code585.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code585.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code585.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code585.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code585.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code585.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code585.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code585.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code585.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code585.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code585.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code585.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code585.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code585.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code585.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code585.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code585.extra 4))⟩, Sum.inl 3)]

private def code586 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 3, 6].get⟩

private def adj586 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 8, 13], [3, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness586 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled586 : Vector Nat 14 := #v[0, 24, 100, 61, 90, 11, 1, 11, 34, 20, 6, 6, 20, 34]

private def vertices586 : Vector code586.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code586.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code586.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code586.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code586.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code586.extra 4))⟩]

private def edges586 : List (code586.Vertex × code586.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code586.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code586.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code586.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code586.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code586.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code586.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code586.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code586.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code586.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code586.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code586.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code586.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code586.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code586.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code586.extra 4))⟩, Sum.inl 3)]

private def code587 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 4, 5].get⟩

private def adj587 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 9, 13], [3, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness587 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled587 : Vector Nat 14 := #v[0, 24, 104, 74, 84, 20, 2, 2, 20, 28, 12, 4, 12, 28]

private def vertices587 : Vector code587.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code587.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code587.extra 4))⟩]

private def edges587 : List (code587.Vertex × code587.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code587.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code587.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code587.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code587.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code587.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code587.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code587.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code587.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code587.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code587.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code587.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code587.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code587.extra 4))⟩, Sum.inl 3)]

private def code588 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 3, 5].get⟩

private def adj588 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 9, 13], [2, 4], [3, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness588 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (6, 2), (3, 2), (4, 2), (7, 2), (8, 4), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled588 : Vector Nat 14 := #v[0, 48, 200, 122, 168, 168, 22, 2, 22, 56, 24, 8, 24, 56]

private def vertices588 : Vector code588.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code588.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code588.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code588.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code588.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code588.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code588.extra 4))⟩]

private def edges588 : List (code588.Vertex × code588.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code588.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code588.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code588.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code588.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code588.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code588.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code588.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code588.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code588.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code588.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code588.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code588.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code588.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code588.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code588.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code588.extra 4))⟩, Sum.inl 3)]

private def code589 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 4, 4].get⟩

private def adj589 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 9], [5, 10, 13], [2, 4], [3, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness589 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled589 : Vector Nat 14 := #v[0, 12, 52, 37, 37, 40, 10, 1, 1, 10, 10, 1, 1, 10]

private def vertices589 : Vector code589.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code589.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code589.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code589.extra 4))⟩]

private def edges589 : List (code589.Vertex × code589.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code589.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code589.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code589.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code589.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code589.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code589.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code589.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code589.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code589.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code589.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code589.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code589.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code589.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code589.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 290, 306, 547, 819],
  [17, 288, 304, 547, 822],
  [17, 288, 304, 548, 821],
  [17, 288, 305, 547, 821],
  [17, 288, 305, 548, 820]
]

macro "mostafaReplayScoreK4From0585To0590" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code585 adj585 witness585 scaled585 4 vertices585 edges585 [16, 290, 306, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code586 adj586 witness586 scaled586 2 vertices586 edges586 [17, 288, 304, 547, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code587 adj587 witness587 scaled587 2 vertices587 edges587 [17, 288, 304, 548, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code588 adj588 witness588 scaled588 4 vertices588 edges588 [17, 288, 305, 547, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code589 adj589 witness589 scaled589 1 vertices589 edges589 [17, 288, 305, 548, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0585To0590
