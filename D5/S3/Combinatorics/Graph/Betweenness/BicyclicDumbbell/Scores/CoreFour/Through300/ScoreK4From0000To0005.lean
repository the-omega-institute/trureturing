/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0000To0005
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

namespace ScoreK4From0000To0005

private def code0 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 0, 5].get⟩

private def adj0 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 4], [2, 5, 9], [1, 2], [3, 6], [5, 7], [6, 8], [7, 9], [3, 8]]

private def witness0 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled0 : Vector Nat 10 := #v[0, 16, 36, 44, 0, 16, 8, 4, 8, 16]

private def vertices0 : Vector code0.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code0.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code0.extra 4))⟩]

private def edges0 : List (code0.Vertex × code0.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code0.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code0.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code0.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code0.extra 4))⟩, Sum.inl 3)]

private def code1 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 1, 4].get⟩

private def adj1 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 4, 5], [5, 6, 9], [1, 2], [2, 3], [3, 7], [6, 8], [7, 9], [3, 8]]

private def witness1 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1 : Vector Nat 10 := #v[0, 8, 18, 21, 0, 20, 6, 1, 1, 6]

private def vertices1 : Vector code1.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1.extra 4))⟩]

private def edges1 : List (code1.Vertex × code1.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1.extra 4))⟩, Sum.inl 3)]

private def code2 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 2, 3].get⟩

private def adj2 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 4, 5], [6, 7, 9], [1, 2], [2, 6], [3, 5], [3, 8], [7, 9], [3, 8]]

private def witness2 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled2 : Vector Nat 10 := #v[0, 16, 36, 37, 0, 40, 40, 7, 1, 7]

private def vertices2 : Vector code2.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code2.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code2.extra 4))⟩]

private def edges2 : List (code2.Vertex × code2.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code2.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code2.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code2.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code2.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code2.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code2.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code2.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inl 3)]

private def code3 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 0, 4].get⟩

private def adj3 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 6, 9], [1, 5], [2, 4], [3, 7], [6, 8], [7, 9], [3, 8]]

private def witness3 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled3 : Vector Nat 10 := #v[0, 22, 42, 42, 2, 6, 12, 2, 2, 12]

private def vertices3 : Vector code3.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code3.extra 4))⟩]

private def edges3 : List (code3.Vertex × code3.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code3.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code3.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code3.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code3.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code3.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inl 3)]

private def code4 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 1, 3].get⟩

private def adj4 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 5, 6], [6, 7, 9], [1, 5], [2, 4], [2, 3], [3, 8], [7, 9], [3, 8]]

private def witness4 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (6, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled4 : Vector Nat 10 := #v[0, 44, 84, 74, 4, 12, 80, 14, 2, 14]

private def vertices4 : Vector code4.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code4.extra 4))⟩]

private def edges4 : List (code4.Vertex × code4.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code4.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code4.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code4.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code4.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 289, 560, 821],
  [16, 288, 289, 561, 820],
  [16, 288, 289, 562, 819],
  [16, 288, 290, 560, 820],
  [16, 288, 290, 561, 819]
]

macro "mostafaReplayScoreK4From0000To0005" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code0 adj0 witness0 scaled0 2 vertices0 edges0 [16, 288, 289, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code1 adj1 witness1 scaled1 1 vertices1 edges1 [16, 288, 289, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code2 adj2 witness2 scaled2 2 vertices2 edges2 [16, 288, 289, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code3 adj3 witness3 scaled3 2 vertices3 edges3 [16, 288, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code4 adj4 witness4 scaled4 4 vertices4 edges4 [16, 288, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0000To0005
