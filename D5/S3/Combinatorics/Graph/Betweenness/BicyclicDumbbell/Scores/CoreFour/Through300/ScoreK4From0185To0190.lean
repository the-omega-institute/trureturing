/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0185To0190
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

namespace ScoreK4From0185To0190

private def code185 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 0, 8].get⟩

private def adj185 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 6, 13], [1, 5], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness185 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled185 : Vector Nat 14 := #v[0, 34, 74, 92, 2, 10, 42, 32, 22, 12, 12, 22, 32, 42]

private def vertices185 : Vector code185.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code185.extra 4))⟩]

private def edges185 : List (code185.Vertex × code185.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code185.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code185.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code185.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code185.extra 4))⟩, Sum.inl 3)]

private def code186 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 1, 7].get⟩

private def adj186 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 6], [6, 7, 13], [1, 5], [2, 4], [2, 3], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness186 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (8, 4), (7, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled186 : Vector Nat 14 := #v[0, 68, 148, 186, 4, 20, 160, 78, 54, 30, 18, 30, 54, 78]

private def vertices186 : Vector code186.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code186.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code186.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code186.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code186.extra 4))⟩]

private def edges186 : List (code186.Vertex × code186.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code186.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code186.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code186.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code186.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code186.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code186.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code186.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code186.extra 4))⟩, Sum.inl 3)]

private def code187 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 2, 6].get⟩

private def adj187 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 6], [7, 8, 13], [1, 5], [2, 4], [2, 7], [3, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness187 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (8, 2), (7, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled187 : Vector Nat 14 := #v[0, 34, 74, 90, 2, 10, 80, 84, 34, 20, 6, 6, 20, 34]

private def vertices187 : Vector code187.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code187.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code187.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code187.extra 4))⟩]

private def edges187 : List (code187.Vertex × code187.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code187.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code187.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code187.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code187.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code187.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code187.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code187.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code187.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code187.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code187.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code187.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code187.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code187.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code187.extra 4))⟩, Sum.inl 3)]

private def code188 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 3, 5].get⟩

private def adj188 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 6], [8, 9, 13], [1, 5], [2, 4], [2, 7], [6, 8], [3, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness188 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(3, 2), (2, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (7, 2), (3, 2), (9, 4), (8, 2), (6, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled188 : Vector Nat 14 := #v[0, 68, 148, 168, 4, 20, 160, 168, 168, 56, 24, 8, 24, 56]

private def vertices188 : Vector code188.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code188.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code188.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code188.extra 4))⟩]

private def edges188 : List (code188.Vertex × code188.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code188.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code188.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code188.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code188.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code188.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code188.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code188.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code188.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code188.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code188.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code188.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code188.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code188.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code188.extra 4))⟩, Sum.inl 3)]

private def code189 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 4, 4].get⟩

private def adj189 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 6], [9, 10, 13], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [3, 8], [3, 11], [10, 12], [11, 13], [3, 12]]

private def witness189 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (0, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (7, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(3, 2), (2, 2), (1, 1), (6, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (2, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (2, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled189 : Vector Nat 14 := #v[0, 34, 74, 74, 2, 10, 80, 84, 84, 80, 20, 2, 2, 20]

private def vertices189 : Vector code189.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code189.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code189.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code189.extra 4))⟩]

private def edges189 : List (code189.Vertex × code189.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code189.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code189.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code189.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code189.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code189.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code189.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code189.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code189.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code189.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code189.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code189.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code189.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code189.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code189.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 290, 560, 824],
  [16, 288, 290, 561, 823],
  [16, 288, 290, 562, 822],
  [16, 288, 290, 563, 821],
  [16, 288, 290, 564, 820]
]

macro "mostafaReplayScoreK4From0185To0190" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code185 adj185 witness185 scaled185 2 vertices185 edges185 [16, 288, 290, 560, 824]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code186 adj186 witness186 scaled186 4 vertices186 edges186 [16, 288, 290, 561, 823]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code187 adj187 witness187 scaled187 2 vertices187 edges187 [16, 288, 290, 562, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code188 adj188 witness188 scaled188 4 vertices188 edges188 [16, 288, 290, 563, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code189 adj189 witness189 scaled189 2 vertices189 edges189 [16, 288, 290, 564, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0185To0190
