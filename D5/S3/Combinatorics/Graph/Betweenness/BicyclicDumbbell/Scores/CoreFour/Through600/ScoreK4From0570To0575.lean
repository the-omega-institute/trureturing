/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0570To0575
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

namespace ScoreK4From0570To0575

private def code570 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 3, 6].get⟩

private def adj570 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 8, 13], [1, 3], [2, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness570 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled570 : Vector Nat 14 := #v[0, 88, 61, 90, 84, 11, 1, 11, 34, 20, 6, 6, 20, 34]

private def vertices570 : Vector code570.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code570.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code570.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code570.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code570.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code570.extra 4))⟩]

private def edges570 : List (code570.Vertex × code570.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code570.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code570.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code570.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code570.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code570.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code570.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code570.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code570.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code570.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code570.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code570.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code570.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code570.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code570.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code570.extra 4))⟩, Sum.inl 3)]

private def code571 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 4, 5].get⟩

private def adj571 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 9, 13], [1, 3], [2, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness571 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (6, 2), (3, 2), (4, 2), (7, 2), (8, 2), (8, 2), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled571 : Vector Nat 14 := #v[0, 94, 74, 84, 84, 20, 2, 2, 20, 28, 12, 4, 12, 28]

private def vertices571 : Vector code571.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code571.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code571.extra 4))⟩]

private def edges571 : List (code571.Vertex × code571.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code571.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code571.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code571.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code571.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code571.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code571.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code571.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code571.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code571.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code571.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code571.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code571.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code571.extra 4))⟩, Sum.inl 3)]

private def code572 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 5, 4].get⟩

private def adj572 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 9], [4, 10, 13], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [2, 8], [3, 11], [10, 12], [11, 13], [3, 12]]

private def witness572 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled572 : Vector Nat 14 := #v[0, 96, 84, 74, 80, 28, 12, 4, 12, 28, 20, 2, 2, 20]

private def vertices572 : Vector code572.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code572.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code572.extra 4))⟩]

private def edges572 : List (code572.Vertex × code572.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code572.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code572.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code572.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code572.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code572.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code572.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code572.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code572.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code572.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code572.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code572.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code572.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code572.extra 4))⟩, Sum.inl 3)]

private def code573 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 6, 3].get⟩

private def adj573 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 13], [4, 10, 12], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 13], [3, 11], [10, 12], [3, 11], [2, 9]]

private def witness573 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 2), (1, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 2), (5, 1)], #v[(5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1), (6, 2)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 2), (1, 1), (0, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (0, 1)]]

private def scaled573 : Vector Nat 14 := #v[0, 94, 90, 61, 72, 34, 20, 6, 6, 20, 11, 1, 11, 34]

private def vertices573 : Vector code573.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code573.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code573.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code573.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code573.extra 4))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code573.extra 3))⟩]

private def edges573 : List (code573.Vertex × code573.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code573.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code573.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code573.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code573.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code573.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code573.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code573.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code573.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code573.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code573.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code573.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code573.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code573.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code573.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code573.extra 4))⟩, Sum.inl 3)]

private def code574 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 3, 5].get⟩

private def adj574 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 9, 13], [1, 5], [3, 4], [2, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness574 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (7, 2), (3, 2), (5, 2), (4, 2), (8, 2), (9, 4), (8, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled574 : Vector Nat 14 := #v[0, 176, 122, 168, 168, 168, 22, 2, 22, 56, 24, 8, 24, 56]

private def vertices574 : Vector code574.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code574.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code574.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code574.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code574.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code574.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code574.extra 4))⟩]

private def edges574 : List (code574.Vertex × code574.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code574.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code574.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code574.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code574.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code574.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code574.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code574.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code574.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code574.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code574.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code574.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code574.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code574.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code574.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code574.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code574.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 305, 547, 822],
  [16, 288, 305, 548, 821],
  [16, 288, 305, 549, 820],
  [16, 288, 305, 550, 819],
  [16, 288, 306, 547, 821]
]

macro "mostafaReplayScoreK4From0570To0575" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code570 adj570 witness570 scaled570 2 vertices570 edges570 [16, 288, 305, 547, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code571 adj571 witness571 scaled571 2 vertices571 edges571 [16, 288, 305, 548, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code572 adj572 witness572 scaled572 2 vertices572 edges572 [16, 288, 305, 549, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code573 adj573 witness573 scaled573 2 vertices573 edges573 [16, 288, 305, 550, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code574 adj574 witness574 scaled574 4 vertices574 edges574 [16, 288, 306, 547, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0570To0575
