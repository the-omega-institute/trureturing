/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4RowsFrom0545To0580
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for 35 four-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK4From0545To0550

private def code545 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 3, 4].get⟩

private def adj545 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 8, 11], [3, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness545 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled545 : Vector Nat 12 := #v[0, 20, 76, 49, 58, 9, 1, 9, 16, 2, 2, 16]

private def vertices545 : Vector code545.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code545.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code545.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code545.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code545.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code545.extra 4))⟩]

private def edges545 : List (code545.Vertex × code545.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code545.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code545.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code545.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code545.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code545.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code545.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code545.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code545.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code545.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code545.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code545.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code545.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code545.extra 4))⟩, Sum.inl 3)]

private def code546 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 3, 3].get⟩

private def adj546 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 9, 11], [2, 4], [3, 7], [6, 8], [3, 7], [4, 10], [9, 11], [4, 10]]

private def witness546 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 4), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 4), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled546 : Vector Nat 12 := #v[0, 40, 152, 98, 98, 112, 18, 2, 18, 18, 2, 18]

private def vertices546 : Vector code546.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code546.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code546.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code546.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code546.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code546.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code546.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code546.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code546.extra 4))⟩]

private def edges546 : List (code546.Vertex × code546.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code546.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code546.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code546.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code546.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code546.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code546.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code546.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code546.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code546.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code546.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code546.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code546.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code546.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code546.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code546.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code546.extra 4))⟩, Sum.inl 3)]

private def code547 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 0, 3, 3].get⟩

private def adj547 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 9, 11], [4, 7], [6, 8], [4, 7], [5, 10], [9, 11], [5, 10]]

private def witness547 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (4, 2), (2, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled547 : Vector Nat 12 := #v[0, 40, 160, 72, 98, 98, 18, 2, 18, 18, 2, 18]

private def vertices547 : Vector code547.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code547.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code547.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code547.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code547.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code547.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code547.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code547.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code547.extra 4))⟩]

private def edges547 : List (code547.Vertex × code547.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code547.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code547.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code547.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code547.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code547.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code547.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code547.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code547.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code547.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code547.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code547.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code547.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code547.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code547.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code547.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code547.extra 4))⟩, Sum.inl 3)]

private def code548 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 3, 6].get⟩

private def adj548 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 7, 12], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness548 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled548 : Vector Nat 13 := #v[0, 78, 55, 78, 10, 1, 10, 30, 18, 6, 6, 18, 30]

private def vertices548 : Vector code548.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code548.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code548.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code548.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code548.extra 4))⟩]

private def edges548 : List (code548.Vertex × code548.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code548.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code548.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code548.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code548.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code548.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code548.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code548.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code548.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code548.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code548.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code548.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code548.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code548.extra 4))⟩, Sum.inl 3)]

private def code549 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 4, 5].get⟩

private def adj549 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 8, 12], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness549 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled549 : Vector Nat 13 := #v[0, 82, 66, 74, 18, 2, 2, 18, 25, 11, 4, 11, 25]

private def vertices549 : Vector code549.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code549.extra 4))⟩]

private def edges549 : List (code549.Vertex × code549.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code549.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code549.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code549.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code549.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code549.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code549.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code549.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code549.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code549.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code549.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code549.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 304, 547, 820],
  [17, 288, 305, 547, 819],
  [18, 288, 304, 547, 819],
  [16, 288, 304, 547, 822],
  [16, 288, 304, 548, 821]
]

macro "mostafaReplayScoreK4From0545To0550" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code545 adj545 witness545 scaled545 2 vertices545 edges545 [17, 288, 304, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code546 adj546 witness546 scaled546 4 vertices546 edges546 [17, 288, 305, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code547 adj547 witness547 scaled547 4 vertices547 edges547 [18, 288, 304, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code548 adj548 witness548 scaled548 2 vertices548 edges548 [16, 288, 304, 547, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code549 adj549 witness549 scaled549 2 vertices549 edges549 [16, 288, 304, 548, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0545To0550

namespace ScoreK4From0550To0555

private def code550 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 3, 5].get⟩

private def adj550 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 8, 12], [1, 3], [2, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness550 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (6, 2), (3, 2), (4, 2), (7, 2), (8, 4), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled550 : Vector Nat 13 := #v[0, 156, 110, 148, 144, 20, 2, 20, 50, 22, 8, 22, 50]

private def vertices550 : Vector code550.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code550.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code550.extra 4))⟩]

private def edges550 : List (code550.Vertex × code550.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code550.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code550.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code550.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code550.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code550.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code550.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code550.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code550.extra 4))⟩, Sum.inl 3)]

private def code551 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 4, 4].get⟩

private def adj551 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 9, 12], [1, 3], [2, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [3, 11]]

private def witness551 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled551 : Vector Nat 13 := #v[0, 41, 33, 33, 35, 9, 1, 1, 9, 9, 1, 1, 9]

private def vertices551 : Vector code551.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code551.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code551.extra 4))⟩]

private def edges551 : List (code551.Vertex × code551.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code551.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code551.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code551.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code551.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code551.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code551.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code551.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code551.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code551.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code551.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code551.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code551.extra 4))⟩, Sum.inl 3)]

private def code552 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 5, 3].get⟩

private def adj552 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 9], [4, 10, 12], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [2, 8], [3, 11], [10, 12], [3, 11]]

private def witness552 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled552 : Vector Nat 13 := #v[0, 164, 148, 110, 128, 50, 22, 8, 22, 50, 20, 2, 20]

private def vertices552 : Vector code552.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code552.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code552.extra 4))⟩]

private def edges552 : List (code552.Vertex × code552.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code552.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code552.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code552.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code552.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code552.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code552.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code552.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code552.extra 4))⟩, Sum.inl 3)]

private def code553 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 3, 4].get⟩

private def adj553 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 9, 12], [1, 5], [3, 4], [2, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [3, 11]]

private def witness553 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled553 : Vector Nat 13 := #v[0, 78, 55, 66, 72, 70, 10, 1, 10, 18, 2, 2, 18]

private def vertices553 : Vector code553.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code553.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code553.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code553.extra 4))⟩]

private def edges553 : List (code553.Vertex × code553.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code553.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code553.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code553.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code553.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code553.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code553.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code553.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code553.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code553.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code553.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code553.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code553.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code553.extra 4))⟩, Sum.inl 3)]

private def code554 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 4, 3].get⟩

private def adj554 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 6, 9], [5, 10, 12], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [2, 8], [3, 11], [10, 12], [3, 11]]

private def witness554 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 2), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled554 : Vector Nat 13 := #v[0, 82, 66, 55, 70, 64, 18, 2, 2, 18, 10, 1, 10]

private def vertices554 : Vector code554.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code554.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code554.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code554.extra 4))⟩]

private def edges554 : List (code554.Vertex × code554.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code554.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code554.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code554.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code554.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code554.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code554.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code554.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code554.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code554.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code554.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code554.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code554.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code554.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 305, 547, 821],
  [16, 288, 305, 548, 820],
  [16, 288, 305, 549, 819],
  [16, 288, 306, 547, 820],
  [16, 288, 306, 548, 819]
]

macro "mostafaReplayScoreK4From0550To0555" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code550 adj550 witness550 scaled550 4 vertices550 edges550 [16, 288, 305, 547, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code551 adj551 witness551 scaled551 1 vertices551 edges551 [16, 288, 305, 548, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code552 adj552 witness552 scaled552 4 vertices552 edges552 [16, 288, 305, 549, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code553 adj553 witness553 scaled553 2 vertices553 edges553 [16, 288, 306, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code554 adj554 witness554 scaled554 2 vertices554 edges554 [16, 288, 306, 548, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0550To0555

namespace ScoreK4From0555To0560

private def code555 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 3, 3, 3].get⟩

private def adj555 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 10, 12], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [2, 8], [3, 11], [10, 12], [3, 11]]

private def witness555 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 2), (7, 1)], #v[(4, 2), (3, 2), (2, 2), (7, 2), (4, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled555 : Vector Nat 13 := #v[0, 156, 110, 110, 144, 140, 128, 20, 2, 20, 20, 2, 20]

private def vertices555 : Vector code555.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code555.extra 4))⟩]

private def edges555 : List (code555.Vertex × code555.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code555.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code555.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code555.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code555.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code555.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code555.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code555.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code555.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code555.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code555.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code555.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code555.extra 4))⟩, Sum.inl 3)]

private def code556 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 1, 3, 4].get⟩

private def adj556 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 9, 12], [1, 4], [2, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness556 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled556 : Vector Nat 13 := #v[0, 82, 55, 64, 66, 70, 10, 1, 10, 18, 2, 2, 18]

private def vertices556 : Vector code556.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code556.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code556.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code556.extra 4))⟩]

private def edges556 : List (code556.Vertex × code556.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code556.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code556.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code556.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code556.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code556.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code556.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code556.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code556.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code556.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code556.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code556.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code556.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code556.extra 4))⟩, Sum.inl 3)]

private def code557 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 2, 3, 3].get⟩

private def adj557 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 10, 12], [1, 6], [4, 5], [2, 8], [7, 9], [2, 8], [4, 11], [10, 12], [4, 11]]

private def witness557 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 2), (7, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (7, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (7, 2), (6, 2), (2, 2), (4, 2), (3, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled557 : Vector Nat 13 := #v[0, 164, 110, 128, 110, 140, 128, 20, 2, 20, 20, 2, 20]

private def vertices557 : Vector code557.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code557.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code557.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code557.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code557.extra 4))⟩]

private def edges557 : List (code557.Vertex × code557.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code557.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code557.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code557.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code557.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code557.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code557.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code557.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code557.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code557.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code557.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code557.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code557.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code557.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code557.extra 4))⟩, Sum.inl 3)]

private def code558 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 3, 5].get⟩

private def adj558 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 8, 12], [3, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness558 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 4), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled558 : Vector Nat 13 := #v[0, 44, 176, 110, 148, 20, 2, 20, 50, 22, 8, 22, 50]

private def vertices558 : Vector code558.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code558.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code558.extra 4))⟩]

private def edges558 : List (code558.Vertex × code558.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code558.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code558.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code558.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code558.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code558.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code558.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code558.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code558.extra 4))⟩, Sum.inl 3)]

private def code559 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 4, 4].get⟩

private def adj559 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 9, 12], [3, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness559 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled559 : Vector Nat 13 := #v[0, 11, 45, 33, 33, 9, 1, 1, 9, 9, 1, 1, 9]

private def vertices559 : Vector code559.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code559.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code559.extra 4))⟩]

private def edges559 : List (code559.Vertex × code559.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code559.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code559.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code559.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code559.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code559.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code559.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code559.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code559.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code559.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code559.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code559.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code559.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 307, 547, 819],
  [16, 289, 305, 547, 820],
  [16, 289, 306, 547, 819],
  [17, 288, 304, 547, 821],
  [17, 288, 304, 548, 820]
]

macro "mostafaReplayScoreK4From0555To0560" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code555 adj555 witness555 scaled555 4 vertices555 edges555 [16, 288, 307, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code556 adj556 witness556 scaled556 2 vertices556 edges556 [16, 289, 305, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code557 adj557 witness557 scaled557 4 vertices557 edges557 [16, 289, 306, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code558 adj558 witness558 scaled558 4 vertices558 edges558 [17, 288, 304, 547, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code559 adj559 witness559 scaled559 1 vertices559 edges559 [17, 288, 304, 548, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0555To0560

namespace ScoreK4From0560To0565

private def code560 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 3, 4].get⟩

private def adj560 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 9, 12], [2, 4], [3, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness560 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled560 : Vector Nat 13 := #v[0, 22, 88, 55, 66, 70, 10, 1, 10, 18, 2, 2, 18]

private def vertices560 : Vector code560.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code560.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code560.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code560.extra 4))⟩]

private def edges560 : List (code560.Vertex × code560.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code560.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code560.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code560.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code560.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code560.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code560.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code560.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code560.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code560.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code560.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code560.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code560.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code560.extra 4))⟩, Sum.inl 3)]

private def code561 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 4, 3].get⟩

private def adj561 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 9], [5, 10, 12], [2, 4], [3, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [4, 11]]

private def witness561 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled561 : Vector Nat 13 := #v[0, 22, 90, 66, 55, 64, 18, 2, 2, 18, 10, 1, 10]

private def vertices561 : Vector code561.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code561.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code561.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code561.extra 4))⟩]

private def edges561 : List (code561.Vertex × code561.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code561.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code561.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code561.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code561.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code561.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code561.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code561.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code561.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code561.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code561.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code561.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code561.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code561.extra 4))⟩, Sum.inl 3)]

private def code562 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 2, 3, 3].get⟩

private def adj562 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 10, 12], [2, 6], [4, 5], [3, 8], [7, 9], [3, 8], [4, 11], [10, 12], [4, 11]]

private def witness562 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled562 : Vector Nat 13 := #v[0, 44, 176, 110, 110, 140, 128, 20, 2, 20, 20, 2, 20]

private def vertices562 : Vector code562.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code562.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code562.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code562.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code562.extra 4))⟩]

private def edges562 : List (code562.Vertex × code562.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code562.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code562.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code562.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code562.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code562.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code562.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code562.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code562.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code562.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code562.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code562.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code562.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code562.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code562.extra 4))⟩, Sum.inl 3)]

private def code563 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 1, 1, 3, 3].get⟩

private def adj563 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 10, 12], [2, 5], [3, 8], [7, 9], [3, 8], [5, 11], [10, 12], [5, 11]]

private def witness563 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (6, 2), (5, 2), (2, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled563 : Vector Nat 13 := #v[0, 44, 180, 110, 128, 110, 128, 20, 2, 20, 20, 2, 20]

private def vertices563 : Vector code563.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code563.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code563.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code563.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code563.extra 4))⟩]

private def edges563 : List (code563.Vertex × code563.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code563.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code563.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code563.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code563.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code563.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code563.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code563.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code563.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code563.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code563.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code563.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code563.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code563.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code563.extra 4))⟩, Sum.inl 3)]

private def code564 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 0, 3, 4].get⟩

private def adj564 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 9, 12], [4, 7], [6, 8], [4, 7], [5, 10], [9, 11], [10, 12], [5, 11]]

private def witness564 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled564 : Vector Nat 13 := #v[0, 22, 94, 40, 55, 66, 10, 1, 10, 18, 2, 2, 18]

private def vertices564 : Vector code564.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code564.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code564.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code564.extra 4))⟩]

private def edges564 : List (code564.Vertex × code564.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code564.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code564.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code564.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code564.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code564.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code564.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code564.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code564.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code564.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code564.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code564.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code564.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code564.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 305, 547, 820],
  [17, 288, 305, 548, 819],
  [17, 288, 306, 547, 819],
  [17, 289, 305, 547, 819],
  [18, 288, 304, 547, 820]
]

macro "mostafaReplayScoreK4From0560To0565" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code560 adj560 witness560 scaled560 2 vertices560 edges560 [17, 288, 305, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code561 adj561 witness561 scaled561 2 vertices561 edges561 [17, 288, 305, 548, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code562 adj562 witness562 scaled562 4 vertices562 edges562 [17, 288, 306, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code563 adj563 witness563 scaled563 4 vertices563 edges563 [17, 289, 305, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code564 adj564 witness564 scaled564 2 vertices564 edges564 [18, 288, 304, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0560To0565

namespace ScoreK4From0565To0570

private def code565 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 1, 3, 3].get⟩

private def adj565 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 10, 12], [2, 5], [4, 8], [7, 9], [4, 8], [5, 11], [10, 12], [5, 11]]

private def witness565 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 4), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled565 : Vector Nat 13 := #v[0, 44, 188, 80, 110, 110, 128, 20, 2, 20, 20, 2, 20]

private def vertices565 : Vector code565.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code565.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code565.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code565.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code565.extra 4))⟩]

private def edges565 : List (code565.Vertex × code565.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code565.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code565.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code565.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code565.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code565.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code565.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code565.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code565.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code565.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code565.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code565.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code565.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code565.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code565.extra 4))⟩, Sum.inl 3)]

private def code566 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[3, 0, 0, 3, 3].get⟩

private def adj566 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 9], [2, 10, 12], [2, 3], [4, 8], [7, 9], [4, 8], [5, 11], [10, 12], [5, 11]]

private def witness566 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (4, 2), (2, 2), (4, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled566 : Vector Nat 13 := #v[0, 44, 192, 80, 110, 110, 108, 20, 2, 20, 20, 2, 20]

private def vertices566 : Vector code566.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code566.extra 4))⟩]

private def edges566 : List (code566.Vertex × code566.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code566.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code566.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code566.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code566.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code566.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code566.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code566.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code566.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code566.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code566.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code566.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code566.extra 4))⟩, Sum.inl 3)]

private def code567 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 3, 7].get⟩

private def adj567 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 7, 13], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness567 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (6, 2), (4, 2), (7, 2), (8, 4), (7, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled567 : Vector Nat 14 := #v[0, 176, 122, 186, 22, 2, 22, 78, 54, 30, 18, 30, 54, 78]

private def vertices567 : Vector code567.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code567.extra 4))⟩]

private def edges567 : List (code567.Vertex × code567.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code567.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code567.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code567.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code567.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code567.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code567.extra 4))⟩, Sum.inl 3)]

private def code568 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 4, 6].get⟩

private def adj568 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 8, 13], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness568 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled568 : Vector Nat 14 := #v[0, 47, 37, 45, 10, 1, 1, 10, 17, 10, 3, 3, 10, 17]

private def vertices568 : Vector code568.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code568.extra 4))⟩]

private def edges568 : List (code568.Vertex × code568.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code568.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code568.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code568.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code568.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code568.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code568.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code568.extra 4))⟩, Sum.inl 3)]

private def code569 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 5, 5].get⟩

private def adj569 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 8], [1, 9, 13], [2, 5], [4, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness569 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled569 : Vector Nat 14 := #v[0, 192, 168, 168, 56, 24, 8, 24, 56, 56, 24, 8, 24, 56]

private def vertices569 : Vector code569.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code569.extra 4))⟩]

private def edges569 : List (code569.Vertex × code569.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code569.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code569.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code569.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code569.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 288, 305, 547, 819],
  [19, 288, 304, 547, 819],
  [16, 288, 304, 547, 823],
  [16, 288, 304, 548, 822],
  [16, 288, 304, 549, 821]
]

macro "mostafaReplayScoreK4From0565To0570" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code565 adj565 witness565 scaled565 4 vertices565 edges565 [18, 288, 305, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code566 adj566 witness566 scaled566 4 vertices566 edges566 [19, 288, 304, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code567 adj567 witness567 scaled567 4 vertices567 edges567 [16, 288, 304, 547, 823]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code568 adj568 witness568 scaled568 1 vertices568 edges568 [16, 288, 304, 548, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code569 adj569 witness569 scaled569 4 vertices569 edges569 [16, 288, 304, 549, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0565To0570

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
