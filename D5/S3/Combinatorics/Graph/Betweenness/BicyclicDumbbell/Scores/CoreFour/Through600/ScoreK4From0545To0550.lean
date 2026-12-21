/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0545To0550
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
