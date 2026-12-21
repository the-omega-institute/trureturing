/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0580To0585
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

namespace ScoreK4From0580To0585

private def code580 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 1, 3, 5].get⟩

private def adj580 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 9, 13], [1, 4], [2, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness580 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (7, 2), (6, 2), (3, 2), (4, 2), (8, 2), (9, 4), (8, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled580 : Vector Nat 14 := #v[0, 188, 122, 144, 168, 168, 22, 2, 22, 56, 24, 8, 24, 56]

private def vertices580 : Vector code580.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code580.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code580.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code580.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code580.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code580.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code580.extra 4))⟩]

private def edges580 : List (code580.Vertex × code580.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code580.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code580.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code580.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code580.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code580.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code580.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code580.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code580.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code580.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code580.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code580.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code580.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code580.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code580.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code580.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code580.extra 4))⟩, Sum.inl 3)]

private def code581 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 1, 4, 4].get⟩

private def adj581 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 9], [1, 2], [5, 10, 13], [1, 4], [2, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness581 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled581 : Vector Nat 14 := #v[0, 48, 37, 40, 37, 40, 10, 1, 1, 10, 10, 1, 1, 10]

private def vertices581 : Vector code581.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code581.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code581.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code581.extra 4))⟩]

private def edges581 : List (code581.Vertex × code581.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code581.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code581.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code581.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code581.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code581.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code581.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code581.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code581.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code581.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code581.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code581.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code581.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code581.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code581.extra 4))⟩, Sum.inl 3)]

private def code582 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 2, 3, 4].get⟩

private def adj582 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 10, 13], [1, 6], [4, 5], [2, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness582 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (7, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (2, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (2, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled582 : Vector Nat 14 := #v[0, 94, 61, 72, 74, 84, 80, 11, 1, 11, 20, 2, 2, 20]

private def vertices582 : Vector code582.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code582.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code582.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code582.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code582.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code582.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code582.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code582.extra 4))⟩]

private def edges582 : List (code582.Vertex × code582.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code582.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code582.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code582.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code582.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code582.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code582.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code582.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code582.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code582.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code582.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code582.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code582.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code582.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code582.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code582.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code582.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code582.extra 4))⟩, Sum.inl 3)]

private def code583 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 2, 4, 3].get⟩

private def adj583 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 10], [1, 2], [6, 11, 13], [1, 6], [4, 5], [2, 8], [7, 9], [8, 10], [2, 9], [4, 12], [11, 13], [4, 12]]

private def witness583 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (7, 1), (5, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (7, 1), (5, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (7, 2), (6, 2), (2, 2), (4, 2), (3, 2), (8, 2), (9, 2), (9, 2), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled583 : Vector Nat 14 := #v[0, 96, 74, 80, 61, 80, 72, 20, 2, 2, 20, 11, 1, 11]

private def vertices583 : Vector code583.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code583.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code583.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code583.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code583.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code583.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code583.extra 4))⟩]

private def edges583 : List (code583.Vertex × code583.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code583.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code583.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code583.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code583.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code583.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code583.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code583.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code583.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code583.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code583.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code583.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code583.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code583.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code583.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code583.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code583.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code583.extra 4))⟩, Sum.inl 3)]

private def code584 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 3, 3, 3].get⟩

private def adj584 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 8, 10], [1, 2], [7, 11, 13], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [2, 9], [4, 12], [11, 13], [4, 12]]

private def witness584 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (8, 1), (9, 2), (8, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (8, 2), (5, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (9, 2), (10, 4), (9, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (8, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (9, 2), (10, 4), (9, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled584 : Vector Nat 14 := #v[0, 188, 122, 144, 122, 168, 160, 144, 22, 2, 22, 22, 2, 22]

private def vertices584 : Vector code584.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code584.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code584.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code584.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code584.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code584.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code584.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code584.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code584.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code584.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code584.extra 4))⟩]

private def edges584 : List (code584.Vertex × code584.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code584.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code584.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code584.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code584.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code584.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code584.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code584.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code584.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code584.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code584.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code584.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code584.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code584.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code584.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code584.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code584.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code584.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code584.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code584.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code584.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 305, 547, 821],
  [16, 289, 305, 548, 820],
  [16, 289, 306, 547, 820],
  [16, 289, 306, 548, 819],
  [16, 289, 307, 547, 819]
]

macro "mostafaReplayScoreK4From0580To0585" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code580 adj580 witness580 scaled580 4 vertices580 edges580 [16, 289, 305, 547, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code581 adj581 witness581 scaled581 1 vertices581 edges581 [16, 289, 305, 548, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code582 adj582 witness582 scaled582 2 vertices582 edges582 [16, 289, 306, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code583 adj583 witness583 scaled583 2 vertices583 edges583 [16, 289, 306, 548, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code584 adj584 witness584 scaled584 4 vertices584 edges584 [16, 289, 307, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0580To0585
