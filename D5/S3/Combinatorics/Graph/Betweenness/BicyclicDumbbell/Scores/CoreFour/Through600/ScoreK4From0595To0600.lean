/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0595To0600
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

namespace ScoreK4From0595To0600

private def code595 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 1, 2, 3, 3].get⟩

private def adj595 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 10], [2, 3], [7, 11, 13], [2, 7], [5, 6], [3, 9], [8, 10], [3, 9], [5, 12], [11, 13], [5, 12]]

private def witness595 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 2), (7, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (7, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (7, 2), (6, 2), (2, 2), (4, 2), (3, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled595 : Vector Nat 14 := #v[0, 48, 208, 122, 144, 122, 160, 144, 22, 2, 22, 22, 2, 22]

private def vertices595 : Vector code595.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code595.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code595.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code595.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code595.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code595.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code595.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code595.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code595.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code595.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code595.extra 4))⟩]

private def edges595 : List (code595.Vertex × code595.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code595.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code595.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code595.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code595.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code595.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code595.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code595.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code595.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code595.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code595.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code595.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code595.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code595.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code595.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code595.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code595.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code595.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code595.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code595.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code595.extra 4))⟩, Sum.inl 3)]

private def code596 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 0, 3, 5].get⟩

private def adj596 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 9, 13], [4, 7], [6, 8], [4, 7], [5, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness596 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (5, 2), (3, 2), (6, 2), (7, 4), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled596 : Vector Nat 14 := #v[0, 48, 216, 88, 122, 168, 22, 2, 22, 56, 24, 8, 24, 56]

private def vertices596 : Vector code596.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code596.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code596.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code596.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code596.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code596.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code596.extra 4))⟩]

private def edges596 : List (code596.Vertex × code596.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code596.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code596.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code596.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code596.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code596.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code596.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code596.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code596.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code596.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code596.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code596.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code596.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code596.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code596.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code596.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code596.extra 4))⟩, Sum.inl 3)]

private def code597 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 0, 4, 4].get⟩

private def adj597 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 9], [2, 10, 13], [4, 7], [6, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness597 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled597 : Vector Nat 14 := #v[0, 12, 55, 22, 37, 37, 10, 1, 1, 10, 10, 1, 1, 10]

private def vertices597 : Vector code597.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code597.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code597.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code597.extra 4))⟩]

private def edges597 : List (code597.Vertex × code597.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code597.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code597.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code597.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code597.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code597.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code597.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code597.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code597.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code597.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code597.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code597.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code597.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code597.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code597.extra 4))⟩, Sum.inl 3)]

private def code598 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 1, 3, 4].get⟩

private def adj598 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 10, 13], [2, 5], [4, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness598 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled598 : Vector Nat 14 := #v[0, 24, 108, 44, 61, 74, 80, 11, 1, 11, 20, 2, 2, 20]

private def vertices598 : Vector code598.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code598.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code598.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code598.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code598.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code598.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code598.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code598.extra 4))⟩]

private def edges598 : List (code598.Vertex × code598.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code598.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code598.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code598.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code598.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code598.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code598.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code598.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code598.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code598.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code598.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code598.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code598.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code598.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code598.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code598.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code598.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code598.extra 4))⟩, Sum.inl 3)]

private def code599 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 1, 4, 3].get⟩

private def adj599 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 10], [6, 11, 13], [2, 5], [4, 8], [7, 9], [8, 10], [4, 9], [5, 12], [11, 13], [5, 12]]

private def witness599 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled599 : Vector Nat 14 := #v[0, 24, 110, 44, 74, 61, 72, 20, 2, 2, 20, 11, 1, 11]

private def vertices599 : Vector code599.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code599.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code599.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code599.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code599.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code599.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code599.extra 4))⟩]

private def edges599 : List (code599.Vertex × code599.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code599.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code599.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code599.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code599.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code599.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code599.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code599.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code599.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code599.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code599.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code599.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code599.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code599.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code599.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code599.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code599.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code599.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 289, 306, 547, 819],
  [18, 288, 304, 547, 821],
  [18, 288, 304, 548, 820],
  [18, 288, 305, 547, 820],
  [18, 288, 305, 548, 819]
]

macro "mostafaReplayScoreK4From0595To0600" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code595 adj595 witness595 scaled595 4 vertices595 edges595 [17, 289, 306, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code596 adj596 witness596 scaled596 4 vertices596 edges596 [18, 288, 304, 547, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code597 adj597 witness597 scaled597 1 vertices597 edges597 [18, 288, 304, 548, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code598 adj598 witness598 scaled598 2 vertices598 edges598 [18, 288, 305, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code599 adj599 witness599 scaled599 2 vertices599 edges599 [18, 288, 305, 548, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0595To0600
