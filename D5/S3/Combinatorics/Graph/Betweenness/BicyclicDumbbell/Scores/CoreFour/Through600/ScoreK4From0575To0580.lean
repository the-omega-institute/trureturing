/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0575To0580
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

namespace ScoreK4From0575To0580

private def code575 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 4, 4].get⟩

private def adj575 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 9], [5, 10, 13], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [2, 8], [3, 11], [10, 12], [11, 13], [3, 12]]

private def witness575 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled575 : Vector Nat 14 := #v[0, 47, 37, 37, 42, 40, 10, 1, 1, 10, 10, 1, 1, 10]

private def vertices575 : Vector code575.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code575.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code575.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code575.extra 4))⟩]

private def edges575 : List (code575.Vertex × code575.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code575.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code575.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code575.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code575.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code575.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code575.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code575.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code575.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code575.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code575.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code575.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code575.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code575.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code575.extra 4))⟩, Sum.inl 3)]

private def code576 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 5, 3].get⟩

private def adj576 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 10], [5, 11, 13], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [2, 9], [3, 12], [11, 13], [3, 12]]

private def witness576 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (7, 1), (8, 2), (7, 1)], #v[(5, 2), (4, 2), (3, 2), (7, 2), (5, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled576 : Vector Nat 14 := #v[0, 192, 168, 122, 160, 144, 56, 24, 8, 24, 56, 22, 2, 22]

private def vertices576 : Vector code576.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code576.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code576.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code576.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code576.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code576.extra 4))⟩]

private def edges576 : List (code576.Vertex × code576.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code576.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code576.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code576.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code576.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code576.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code576.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code576.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code576.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code576.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code576.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code576.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code576.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code576.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code576.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code576.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code576.extra 4))⟩, Sum.inl 3)]

private def code577 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 3, 3, 4].get⟩

private def adj577 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 10, 13], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [2, 8], [3, 11], [10, 12], [11, 13], [3, 12]]

private def witness577 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 2), (3, 2), (2, 2), (7, 2), (4, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (7, 1), (2, 1), (5, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (7, 1), (2, 1), (5, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled577 : Vector Nat 14 := #v[0, 88, 61, 74, 84, 84, 80, 11, 1, 11, 20, 2, 2, 20]

private def vertices577 : Vector code577.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code577.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code577.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code577.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code577.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code577.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code577.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code577.extra 4))⟩]

private def edges577 : List (code577.Vertex × code577.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code577.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code577.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code577.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code577.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code577.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code577.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code577.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code577.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code577.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code577.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code577.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code577.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code577.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code577.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code577.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code577.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code577.extra 4))⟩, Sum.inl 3)]

private def code578 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 3, 4, 3].get⟩

private def adj578 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 10], [6, 11, 13], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [2, 9], [3, 12], [11, 13], [3, 12]]

private def witness578 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (8, 2), (9, 2), (9, 2), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled578 : Vector Nat 14 := #v[0, 94, 74, 61, 84, 80, 72, 20, 2, 2, 20, 11, 1, 11]

private def vertices578 : Vector code578.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code578.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code578.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code578.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code578.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code578.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code578.extra 4))⟩]

private def edges578 : List (code578.Vertex × code578.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code578.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code578.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code578.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code578.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code578.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code578.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code578.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code578.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code578.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code578.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code578.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code578.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code578.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code578.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code578.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code578.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code578.extra 4))⟩, Sum.inl 3)]

private def code579 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 4, 3, 3].get⟩

private def adj579 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 10], [7, 11, 13], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [2, 9], [3, 12], [11, 13], [3, 12]]

private def witness579 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 2), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (8, 1), (9, 2), (8, 1)], #v[(4, 2), (3, 2), (2, 2), (8, 2), (4, 2), (5, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (9, 2), (10, 4), (9, 2)], #v[(3, 1), (2, 1), (1, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (8, 1), (9, 2), (8, 1)], #v[(7, 1), (6, 1), (7, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (8, 2), (2, 2), (6, 2), (5, 2), (4, 2), (3, 2), (9, 2), (10, 4), (9, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (7, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled579 : Vector Nat 14 := #v[0, 176, 122, 122, 168, 168, 160, 144, 22, 2, 22, 22, 2, 22]

private def vertices579 : Vector code579.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code579.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code579.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code579.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code579.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code579.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code579.extra 4))⟩]

private def edges579 : List (code579.Vertex × code579.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code579.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code579.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code579.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code579.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code579.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code579.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code579.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code579.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code579.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code579.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code579.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code579.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code579.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code579.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code579.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code579.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code579.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 306, 548, 820],
  [16, 288, 306, 549, 819],
  [16, 288, 307, 547, 820],
  [16, 288, 307, 548, 819],
  [16, 288, 308, 547, 819]
]

macro "mostafaReplayScoreK4From0575To0580" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code575 adj575 witness575 scaled575 1 vertices575 edges575 [16, 288, 306, 548, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code576 adj576 witness576 scaled576 4 vertices576 edges576 [16, 288, 306, 549, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code577 adj577 witness577 scaled577 2 vertices577 edges577 [16, 288, 307, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code578 adj578 witness578 scaled578 2 vertices578 edges578 [16, 288, 307, 548, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code579 adj579 witness579 scaled579 4 vertices579 edges579 [16, 288, 308, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0575To0580
