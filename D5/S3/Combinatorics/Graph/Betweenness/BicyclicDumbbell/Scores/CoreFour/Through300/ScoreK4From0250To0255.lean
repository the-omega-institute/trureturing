/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0250To0255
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

namespace ScoreK4From0250To0255

private def code250 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 1, 4].get⟩

private def adj250 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [9, 10, 13], [2, 6], [5, 7], [6, 8], [3, 7], [3, 4], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness250 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled250 : Vector Nat 14 := #v[0, 24, 66, 94, 74, 16, 6, 10, 24, 80, 20, 2, 2, 20]

private def vertices250 : Vector code250.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code250.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code250.extra 4))⟩]

private def edges250 : List (code250.Vertex × code250.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code250.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code250.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code250.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code250.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code250.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code250.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code250.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code250.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code250.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code250.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code250.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code250.extra 4))⟩, Sum.inl 3)]

private def code251 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 2, 3].get⟩

private def adj251 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [10, 11, 13], [2, 6], [5, 7], [6, 8], [3, 7], [3, 10], [4, 9], [4, 12], [11, 13], [4, 12]]

private def witness251 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (8, 4), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled251 : Vector Nat 14 := #v[0, 48, 132, 188, 122, 32, 12, 20, 48, 160, 144, 22, 2, 22]

private def vertices251 : Vector code251.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code251.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code251.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code251.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code251.extra 4))⟩]

private def edges251 : List (code251.Vertex × code251.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code251.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code251.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code251.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code251.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code251.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code251.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code251.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code251.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code251.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code251.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code251.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code251.extra 4))⟩, Sum.inl 3)]

private def code252 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 5, 0, 4].get⟩

private def adj252 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 10, 13], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [11, 13], [4, 12]]

private def witness252 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled252 : Vector Nat 14 := #v[0, 12, 35, 47, 37, 12, 5, 3, 8, 15, 10, 1, 1, 10]

private def vertices252 : Vector code252.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code252.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code252.extra 4))⟩]

private def edges252 : List (code252.Vertex × code252.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code252.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code252.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code252.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code252.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code252.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code252.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code252.extra 4))⟩, Sum.inl 3)]

private def code253 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 5, 1, 3].get⟩

private def adj253 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 10], [9, 11, 13], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [3, 8], [4, 12], [11, 13], [4, 12]]

private def witness253 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 2), (7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled253 : Vector Nat 14 := #v[0, 24, 70, 94, 61, 24, 10, 6, 16, 72, 30, 11, 1, 11]

private def vertices253 : Vector code253.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code253.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code253.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code253.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code253.extra 4))⟩]

private def edges253 : List (code253.Vertex × code253.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code253.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code253.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code253.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code253.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code253.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code253.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code253.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code253.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code253.extra 4))⟩, Sum.inl 3)]

private def code254 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 6, 0, 3].get⟩

private def adj254 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 13], [3, 10, 12], [2, 6], [5, 7], [6, 8], [7, 9], [8, 13], [4, 11], [10, 12], [4, 11], [3, 9]]

private def witness254 : Vector (Vector (Nat × Nat) 14) 14 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 4), (6, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]

private def scaled254 : Vector Nat 14 := #v[0, 48, 146, 182, 122, 62, 38, 22, 26, 46, 22, 2, 22, 70]

private def vertices254 : Vector code254.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code254.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code254.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code254.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code254.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code254.extra 2))⟩]

private def edges254 : List (code254.Vertex × code254.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code254.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code254.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code254.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code254.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code254.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code254.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code254.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code254.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 292, 561, 820],
  [17, 288, 292, 562, 819],
  [17, 288, 293, 560, 820],
  [17, 288, 293, 561, 819],
  [17, 288, 294, 560, 819]
]

macro "mostafaReplayScoreK4From0250To0255" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code250 adj250 witness250 scaled250 2 vertices250 edges250 [17, 288, 292, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code251 adj251 witness251 scaled251 4 vertices251 edges251 [17, 288, 292, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code252 adj252 witness252 scaled252 1 vertices252 edges252 [17, 288, 293, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code253 adj253 witness253 scaled253 2 vertices253 edges253 [17, 288, 293, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code254 adj254 witness254 scaled254 4 vertices254 edges254 [17, 288, 294, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0250To0255
