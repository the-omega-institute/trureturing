/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0035To0040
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

namespace ScoreK4From0035To0040

private def code35 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 1, 3].get⟩

private def adj35 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [7, 8, 10], [2, 6], [3, 5], [3, 4], [4, 9], [8, 10], [4, 9]]

private def witness35 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 2), (6, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled35 : Vector Nat 11 := #v[0, 36, 76, 106, 86, 6, 12, 96, 16, 2, 16]

private def vertices35 : Vector code35.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code35.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code35.extra 4))⟩]

private def edges35 : List (code35.Vertex × code35.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code35.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code35.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code35.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code35.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code35.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code35.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code35.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code35.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code35.extra 4))⟩, Sum.inl 3)]

private def code36 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 3, 0, 3].get⟩

private def adj36 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 8, 10], [2, 6], [5, 7], [3, 6], [4, 9], [8, 10], [4, 9]]

private def witness36 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled36 : Vector Nat 11 := #v[0, 18, 42, 54, 43, 6, 2, 10, 8, 1, 8]

private def vertices36 : Vector code36.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code36.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code36.extra 4))⟩]

private def edges36 : List (code36.Vertex × code36.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code36.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code36.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code36.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code36.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code36.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code36.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code36.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code36.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code36.extra 4))⟩, Sum.inl 3)]

private def code37 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 0, 4].get⟩

private def adj37 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 6], [2, 3], [3, 7, 10], [2, 3], [5, 8], [7, 9], [8, 10], [5, 9]]

private def witness37 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled37 : Vector Nat 11 := #v[0, 18, 33, 51, 18, 50, 18, 14, 2, 2, 14]

private def vertices37 : Vector code37.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code37.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code37.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code37.extra 4))⟩]

private def edges37 : List (code37.Vertex × code37.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code37.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code37.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code37.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code37.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code37.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code37.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code37.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code37.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inl 3)]

private def code38 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 1, 3].get⟩

private def adj38 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 6, 7], [2, 3], [7, 8, 10], [2, 3], [3, 5], [5, 9], [8, 10], [5, 9]]

private def witness38 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (6, 2), (3, 1), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (6, 4), (4, 2), (5, 2), (2, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled38 : Vector Nat 11 := #v[0, 36, 66, 102, 36, 86, 36, 96, 16, 2, 16]

private def vertices38 : Vector code38.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code38.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code38.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code38.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code38.extra 4))⟩]

private def edges38 : List (code38.Vertex × code38.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code38.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code38.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code38.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code38.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code38.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code38.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code38.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code38.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inl 3)]

private def code39 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 2, 0, 3].get⟩

private def adj39 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 8, 10], [2, 7], [3, 6], [5, 9], [8, 10], [5, 9]]

private def witness39 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled39 : Vector Nat 11 := #v[0, 18, 34, 50, 30, 43, 6, 10, 8, 1, 8]

private def vertices39 : Vector code39.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code39.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code39.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code39.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code39.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code39.extra 4))⟩]

private def edges39 : List (code39.Vertex × code39.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code39.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code39.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code39.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code39.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code39.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code39.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code39.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code39.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code39.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code39.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code39.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 290, 561, 819],
  [17, 288, 291, 560, 819],
  [17, 289, 289, 560, 820],
  [17, 289, 289, 561, 819],
  [17, 289, 290, 560, 819]
]

macro "mostafaReplayScoreK4From0035To0040" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code35 adj35 witness35 scaled35 4 vertices35 edges35 [17, 288, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code36 adj36 witness36 scaled36 2 vertices36 edges36 [17, 288, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code37 adj37 witness37 scaled37 2 vertices37 edges37 [17, 289, 289, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code38 adj38 witness38 scaled38 4 vertices38 edges38 [17, 289, 289, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code39 adj39 witness39 scaled39 2 vertices39 edges39 [17, 289, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0035To0040
