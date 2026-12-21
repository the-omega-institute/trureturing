/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0590To0595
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

namespace ScoreK4From0590To0595

private def code590 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 5, 3].get⟩

private def adj590 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 10], [5, 11, 13], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [3, 9], [4, 12], [11, 13], [4, 12]]

private def witness590 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (6, 1), (7, 2), (6, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 2), (8, 4), (7, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled590 : Vector Nat 14 := #v[0, 48, 208, 168, 122, 144, 56, 24, 8, 24, 56, 22, 2, 22]

private def vertices590 : Vector code590.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code590.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code590.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code590.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code590.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code590.extra 4))⟩]

private def edges590 : List (code590.Vertex × code590.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code590.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code590.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code590.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code590.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code590.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code590.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code590.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code590.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code590.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code590.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code590.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code590.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code590.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code590.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code590.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code590.extra 4))⟩, Sum.inl 3)]

private def code591 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 2, 3, 4].get⟩

private def adj591 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 10, 13], [2, 6], [4, 5], [3, 8], [7, 9], [3, 8], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness591 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled591 : Vector Nat 14 := #v[0, 24, 100, 61, 74, 84, 80, 11, 1, 11, 20, 2, 2, 20]

private def vertices591 : Vector code591.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code591.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code591.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code591.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code591.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code591.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code591.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code591.extra 4))⟩]

private def edges591 : List (code591.Vertex × code591.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code591.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code591.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code591.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code591.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code591.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code591.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code591.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code591.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code591.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code591.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code591.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code591.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code591.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code591.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code591.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code591.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code591.extra 4))⟩, Sum.inl 3)]

private def code592 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 2, 4, 3].get⟩

private def adj592 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 10], [6, 11, 13], [2, 6], [4, 5], [3, 8], [7, 9], [8, 10], [3, 9], [4, 12], [11, 13], [4, 12]]

private def witness592 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 2), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled592 : Vector Nat 14 := #v[0, 24, 104, 74, 61, 80, 72, 20, 2, 2, 20, 11, 1, 11]

private def vertices592 : Vector code592.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code592.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code592.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code592.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code592.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code592.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code592.extra 4))⟩]

private def edges592 : List (code592.Vertex × code592.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code592.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code592.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code592.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code592.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code592.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code592.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code592.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code592.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code592.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code592.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code592.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code592.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code592.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code592.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code592.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code592.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code592.extra 4))⟩, Sum.inl 3)]

private def code593 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 3, 3, 3].get⟩

private def adj593 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 10], [7, 11, 13], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [3, 9], [4, 12], [11, 13], [4, 12]]

private def witness593 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 2), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 2), (7, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (7, 2), (4, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled593 : Vector Nat 14 := #v[0, 48, 200, 122, 122, 168, 160, 144, 22, 2, 22, 22, 2, 22]

private def vertices593 : Vector code593.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code593.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code593.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code593.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code593.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code593.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code593.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code593.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code593.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code593.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code593.extra 4))⟩]

private def edges593 : List (code593.Vertex × code593.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code593.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code593.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code593.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code593.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code593.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code593.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code593.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code593.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code593.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code593.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code593.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code593.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code593.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code593.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code593.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code593.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code593.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code593.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code593.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code593.extra 4))⟩, Sum.inl 3)]

private def code594 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 1, 1, 3, 4].get⟩

private def adj594 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 10, 13], [2, 5], [3, 8], [7, 9], [3, 8], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness594 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled594 : Vector Nat 14 := #v[0, 24, 104, 61, 72, 74, 80, 11, 1, 11, 20, 2, 2, 20]

private def vertices594 : Vector code594.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code594.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code594.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code594.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code594.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code594.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code594.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code594.extra 4))⟩]

private def edges594 : List (code594.Vertex × code594.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code594.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code594.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code594.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code594.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code594.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code594.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code594.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code594.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code594.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code594.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code594.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code594.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code594.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code594.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code594.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code594.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code594.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 305, 549, 819],
  [17, 288, 306, 547, 820],
  [17, 288, 306, 548, 819],
  [17, 288, 307, 547, 819],
  [17, 289, 305, 547, 820]
]

macro "mostafaReplayScoreK4From0590To0595" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code590 adj590 witness590 scaled590 4 vertices590 edges590 [17, 288, 305, 549, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code591 adj591 witness591 scaled591 2 vertices591 edges591 [17, 288, 306, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code592 adj592 witness592 scaled592 2 vertices592 edges592 [17, 288, 306, 548, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code593 adj593 witness593 scaled593 4 vertices593 edges593 [17, 288, 307, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code594 adj594 witness594 scaled594 2 vertices594 edges594 [17, 289, 305, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0590To0595
