/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4RowsFrom0035To0070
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

namespace ScoreK4From0040To0045

private def code40 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 0, 4].get⟩

private def adj40 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 6], [4, 7, 10], [2, 4], [5, 8], [7, 9], [8, 10], [5, 9]]

private def witness40 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled40 : Vector Nat 11 := #v[0, 9, 21, 16, 25, 25, 0, 7, 1, 1, 7]

private def vertices40 : Vector code40.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code40.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code40.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code40.extra 4))⟩]

private def edges40 : List (code40.Vertex × code40.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code40.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code40.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code40.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code40.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code40.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code40.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code40.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code40.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inl 3)]

private def code41 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 1, 3].get⟩

private def adj41 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 6, 7], [7, 8, 10], [2, 4], [4, 5], [5, 9], [8, 10], [5, 9]]

private def witness41 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled41 : Vector Nat 11 := #v[0, 18, 42, 32, 50, 43, 0, 48, 8, 1, 8]

private def vertices41 : Vector code41.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code41.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code41.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code41.extra 4))⟩]

private def edges41 : List (code41.Vertex × code41.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code41.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code41.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code41.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code41.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code41.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code41.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inl 3)]

private def code42 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 0, 3].get⟩

private def adj42 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 8, 10], [2, 7], [4, 6], [5, 9], [8, 10], [5, 9]]

private def witness42 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 2), (5, 4), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled42 : Vector Nat 11 := #v[0, 36, 94, 64, 104, 86, 8, 10, 16, 2, 16]

private def vertices42 : Vector code42.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code42.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code42.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code42.extra 4))⟩]

private def edges42 : List (code42.Vertex × code42.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code42.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code42.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code42.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code42.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code42.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code42.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code42.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code42.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code42.extra 4))⟩, Sum.inl 3)]

private def code43 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 1, 1, 0, 3].get⟩

private def adj43 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 7], [2, 4], [4, 8, 10], [2, 4], [6, 9], [8, 10], [6, 9]]

private def witness43 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (6, 2), (4, 1), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (5, 4), (6, 4), (3, 2), (4, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled43 : Vector Nat 11 := #v[0, 36, 86, 64, 98, 40, 86, 40, 16, 2, 16]

private def vertices43 : Vector code43.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code43.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code43.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code43.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code43.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code43.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code43.extra 4))⟩]

private def edges43 : List (code43.Vertex × code43.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code43.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code43.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code43.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code43.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code43.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code43.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code43.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code43.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code43.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code43.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code43.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code43.extra 4))⟩, Sum.inl 3)]

private def code44 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[3, 0, 1, 0, 3].get⟩

private def adj44 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 7], [4, 8, 10], [2, 3], [2, 4], [5, 9], [8, 10], [5, 9]]

private def witness44 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled44 : Vector Nat 11 := #v[0, 18, 48, 32, 48, 43, 42, 0, 8, 1, 8]

private def vertices44 : Vector code44.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code44.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code44.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code44.extra 4))⟩]

private def edges44 : List (code44.Vertex × code44.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code44.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code44.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code44.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code44.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code44.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code44.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code44.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code44.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code44.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [18, 288, 289, 560, 820],
  [18, 288, 289, 561, 819],
  [18, 288, 290, 560, 819],
  [18, 289, 289, 560, 819],
  [19, 288, 289, 560, 819]
]

macro "mostafaReplayScoreK4From0040To0045" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code40 adj40 witness40 scaled40 1 vertices40 edges40 [18, 288, 289, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code41 adj41 witness41 scaled41 2 vertices41 edges41 [18, 288, 289, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code42 adj42 witness42 scaled42 4 vertices42 edges42 [18, 288, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code43 adj43 witness43 scaled43 4 vertices43 edges43 [18, 289, 289, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code44 adj44 witness44 scaled44 2 vertices44 edges44 [19, 288, 289, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0040To0045

namespace ScoreK4From0045To0050

private def code45 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 0, 7].get⟩

private def adj45 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 4], [2, 5, 11], [1, 2], [3, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness45 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled45 : Vector Nat 12 := #v[0, 20, 48, 65, 0, 29, 21, 13, 9, 13, 21, 29]

private def vertices45 : Vector code45.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code45.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code45.extra 4))⟩]

private def edges45 : List (code45.Vertex × code45.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code45.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code45.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inl 3)]

private def code46 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 1, 6].get⟩

private def adj46 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 4, 5], [5, 6, 11], [1, 2], [2, 3], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness46 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled46 : Vector Nat 12 := #v[0, 10, 24, 33, 0, 28, 13, 8, 3, 3, 8, 13]

private def vertices46 : Vector code46.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code46.extra 4))⟩]

private def edges46 : List (code46.Vertex × code46.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code46.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code46.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code46.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code46.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code46.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code46.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code46.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inl 3)]

private def code47 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 2, 5].get⟩

private def adj47 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 4, 5], [6, 7, 11], [1, 2], [2, 6], [3, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness47 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled47 : Vector Nat 12 := #v[0, 20, 48, 64, 0, 56, 60, 22, 10, 4, 10, 22]

private def vertices47 : Vector code47.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code47.extra 4))⟩]

private def edges47 : List (code47.Vertex × code47.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code47.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code47.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inl 3)]

private def code48 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 3, 4].get⟩

private def adj48 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 4, 5], [7, 8, 11], [1, 2], [2, 6], [5, 7], [3, 6], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness48 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled48 : Vector Nat 12 := #v[0, 10, 24, 29, 0, 28, 30, 30, 8, 1, 1, 8]

private def vertices48 : Vector code48.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code48.extra 4))⟩]

private def edges48 : List (code48.Vertex × code48.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code48.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code48.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code48.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inl 3)]

private def code49 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 4, 3].get⟩

private def adj49 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 4, 5], [8, 9, 11], [1, 2], [2, 6], [5, 7], [6, 8], [3, 7], [3, 10], [9, 11], [3, 10]]

private def witness49 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (0, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (2, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled49 : Vector Nat 12 := #v[0, 20, 48, 49, 0, 56, 60, 60, 56, 9, 1, 9]

private def vertices49 : Vector code49.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code49.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code49.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code49.extra 4))⟩]

private def edges49 : List (code49.Vertex × code49.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code49.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code49.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code49.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code49.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code49.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code49.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 289, 560, 823],
  [16, 288, 289, 561, 822],
  [16, 288, 289, 562, 821],
  [16, 288, 289, 563, 820],
  [16, 288, 289, 564, 819]
]

macro "mostafaReplayScoreK4From0045To0050" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code45 adj45 witness45 scaled45 2 vertices45 edges45 [16, 288, 289, 560, 823]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code46 adj46 witness46 scaled46 1 vertices46 edges46 [16, 288, 289, 561, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code47 adj47 witness47 scaled47 2 vertices47 edges47 [16, 288, 289, 562, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code48 adj48 witness48 scaled48 1 vertices48 edges48 [16, 288, 289, 563, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code49 adj49 witness49 scaled49 2 vertices49 edges49 [16, 288, 289, 564, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0045To0050

namespace ScoreK4From0050To0055

private def code50 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 0, 6].get⟩

private def adj50 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 6, 11], [1, 5], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness50 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled50 : Vector Nat 12 := #v[0, 28, 58, 66, 2, 8, 26, 16, 6, 6, 16, 26]

private def vertices50 : Vector code50.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code50.extra 4))⟩]

private def edges50 : List (code50.Vertex × code50.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inl 3)]

private def code51 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 1, 5].get⟩

private def adj51 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 6], [6, 7, 11], [1, 5], [2, 4], [2, 3], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness51 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (7, 4), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled51 : Vector Nat 12 := #v[0, 56, 116, 128, 4, 16, 120, 44, 20, 8, 20, 44]

private def vertices51 : Vector code51.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code51.extra 4))⟩]

private def edges51 : List (code51.Vertex × code51.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code51.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code51.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code51.extra 4))⟩, Sum.inl 3)]

private def code52 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 2, 4].get⟩

private def adj52 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 6], [7, 8, 11], [1, 5], [2, 4], [2, 7], [3, 6], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness52 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled52 : Vector Nat 12 := #v[0, 28, 58, 58, 2, 8, 60, 60, 16, 2, 2, 16]

private def vertices52 : Vector code52.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code52.extra 4))⟩]

private def edges52 : List (code52.Vertex × code52.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inl 3)]

private def code53 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 3, 3].get⟩

private def adj53 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 6], [8, 9, 11], [1, 5], [2, 4], [2, 7], [6, 8], [3, 7], [3, 10], [9, 11], [3, 10]]

private def witness53 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(3, 2), (2, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (2, 2), (8, 4), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled53 : Vector Nat 12 := #v[0, 56, 116, 98, 4, 16, 120, 120, 112, 18, 2, 18]

private def vertices53 : Vector code53.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code53.extra 4))⟩]

private def edges53 : List (code53.Vertex × code53.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code53.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code53.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code53.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code53.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code53.extra 4))⟩, Sum.inl 3)]

private def code54 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 0, 5].get⟩

private def adj54 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 7, 11], [1, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness54 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled54 : Vector Nat 12 := #v[0, 34, 64, 64, 4, 2, 14, 22, 10, 4, 10, 22]

private def vertices54 : Vector code54.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code54.extra 4))⟩]

private def edges54 : List (code54.Vertex × code54.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 290, 560, 822],
  [16, 288, 290, 561, 821],
  [16, 288, 290, 562, 820],
  [16, 288, 290, 563, 819],
  [16, 288, 291, 560, 821]
]

macro "mostafaReplayScoreK4From0050To0055" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code50 adj50 witness50 scaled50 2 vertices50 edges50 [16, 288, 290, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code51 adj51 witness51 scaled51 4 vertices51 edges51 [16, 288, 290, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code52 adj52 witness52 scaled52 2 vertices52 edges52 [16, 288, 290, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code53 adj53 witness53 scaled53 4 vertices53 edges53 [16, 288, 290, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code54 adj54 witness54 scaled54 2 vertices54 edges54 [16, 288, 291, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0050To0055

namespace ScoreK4From0055To0060

private def code55 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 1, 4].get⟩

private def adj55 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 7], [7, 8, 11], [1, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness55 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled55 : Vector Nat 12 := #v[0, 17, 32, 29, 2, 1, 7, 30, 8, 1, 1, 8]

private def vertices55 : Vector code55.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code55.extra 4))⟩]

private def edges55 : List (code55.Vertex × code55.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code55.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code55.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code55.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code55.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code55.extra 4))⟩, Sum.inl 3)]

private def code56 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 2, 3].get⟩

private def adj56 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 7], [8, 9, 11], [1, 5], [4, 6], [2, 5], [2, 8], [3, 7], [3, 10], [9, 11], [3, 10]]

private def witness56 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (7, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled56 : Vector Nat 12 := #v[0, 34, 64, 49, 4, 2, 14, 60, 56, 9, 1, 9]

private def vertices56 : Vector code56.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code56.extra 4))⟩]

private def edges56 : List (code56.Vertex × code56.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code56.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code56.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code56.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inl 3)]

private def code57 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 0, 4].get⟩

private def adj57 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 8, 11], [1, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness57 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled57 : Vector Nat 12 := #v[0, 39, 67, 58, 12, 5, 9, 20, 16, 2, 2, 16]

private def vertices57 : Vector code57.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code57.extra 4))⟩]

private def edges57 : List (code57.Vertex × code57.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code57.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code57.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code57.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code57.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code57.extra 4))⟩, Sum.inl 3)]

private def code58 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 1, 3].get⟩

private def adj58 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 7, 8], [8, 9, 11], [1, 5], [4, 6], [5, 7], [2, 6], [2, 3], [3, 10], [9, 11], [3, 10]]

private def witness58 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled58 : Vector Nat 12 := #v[0, 78, 134, 98, 24, 10, 18, 40, 112, 18, 2, 18]

private def vertices58 : Vector code58.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code58.extra 4))⟩]

private def edges58 : List (code58.Vertex × code58.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code58.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code58.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inl 3)]

private def code59 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 5, 0, 3].get⟩

private def adj59 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 9, 11], [1, 5], [4, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [3, 10]]

private def witness59 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled59 : Vector Nat 12 := #v[0, 42, 66, 49, 18, 8, 6, 14, 24, 9, 1, 9]

private def vertices59 : Vector code59.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code59.extra 4))⟩]

private def edges59 : List (code59.Vertex × code59.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code59.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code59.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code59.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 291, 561, 820],
  [16, 288, 291, 562, 819],
  [16, 288, 292, 560, 820],
  [16, 288, 292, 561, 819],
  [16, 288, 293, 560, 819]
]

macro "mostafaReplayScoreK4From0055To0060" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code55 adj55 witness55 scaled55 1 vertices55 edges55 [16, 288, 291, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code56 adj56 witness56 scaled56 2 vertices56 edges56 [16, 288, 291, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code57 adj57 witness57 scaled57 2 vertices57 edges57 [16, 288, 292, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code58 adj58 witness58 scaled58 4 vertices58 edges58 [16, 288, 292, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code59 adj59 witness59 scaled59 2 vertices59 edges59 [16, 288, 293, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0055To0060

namespace ScoreK4From0060To0065

private def code60 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 0, 6].get⟩

private def adj60 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 5], [1, 2], [2, 6, 11], [1, 2], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness60 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled60 : Vector Nat 12 := #v[0, 21, 57, 16, 66, 16, 26, 16, 6, 6, 16, 26]

private def vertices60 : Vector code60.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code60.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code60.extra 4))⟩]

private def edges60 : List (code60.Vertex × code60.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code60.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code60.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inl 3)]

private def code61 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 1, 5].get⟩

private def adj61 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [6, 7, 11], [1, 2], [2, 4], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness61 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 4), (7, 4), (5, 2), (6, 2), (3, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled61 : Vector Nat 12 := #v[0, 42, 114, 32, 128, 32, 120, 44, 20, 8, 20, 44]

private def vertices61 : Vector code61.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code61.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code61.extra 4))⟩]

private def edges61 : List (code61.Vertex × code61.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code61.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code61.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code61.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code61.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code61.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code61.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code61.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inl 3)]

private def code62 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 2, 4].get⟩

private def adj62 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [7, 8, 11], [1, 2], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness62 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled62 : Vector Nat 12 := #v[0, 21, 57, 16, 58, 16, 60, 60, 16, 2, 2, 16]

private def vertices62 : Vector code62.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code62.extra 4))⟩]

private def edges62 : List (code62.Vertex × code62.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code62.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code62.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code62.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code62.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code62.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code62.extra 4))⟩, Sum.inl 3)]

private def code63 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 3, 3].get⟩

private def adj63 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [8, 9, 11], [1, 2], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [4, 10]]

private def witness63 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (6, 2), (7, 2), (2, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled63 : Vector Nat 12 := #v[0, 42, 114, 32, 98, 32, 120, 120, 112, 18, 2, 18]

private def vertices63 : Vector code63.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code63.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code63.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code63.extra 4))⟩]

private def edges63 : List (code63.Vertex × code63.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code63.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code63.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code63.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code63.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code63.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code63.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code63.extra 4))⟩, Sum.inl 3)]

private def code64 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 0, 5].get⟩

private def adj64 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 7, 11], [1, 6], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness64 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled64 : Vector Nat 12 := #v[0, 22, 62, 28, 64, 4, 14, 22, 10, 4, 10, 22]

private def vertices64 : Vector code64.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code64.extra 4))⟩]

private def edges64 : List (code64.Vertex × code64.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code64.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code64.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code64.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code64.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code64.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code64.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 289, 560, 822],
  [16, 289, 289, 561, 821],
  [16, 289, 289, 562, 820],
  [16, 289, 289, 563, 819],
  [16, 289, 290, 560, 821]
]

macro "mostafaReplayScoreK4From0060To0065" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code60 adj60 witness60 scaled60 2 vertices60 edges60 [16, 289, 289, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code61 adj61 witness61 scaled61 4 vertices61 edges61 [16, 289, 289, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code62 adj62 witness62 scaled62 2 vertices62 edges62 [16, 289, 289, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code63 adj63 witness63 scaled63 4 vertices63 edges63 [16, 289, 289, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code64 adj64 witness64 scaled64 2 vertices64 edges64 [16, 289, 290, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0060To0065

namespace ScoreK4From0065To0070

private def code65 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 1, 4].get⟩

private def adj65 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [7, 8, 11], [1, 6], [2, 5], [2, 4], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness65 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled65 : Vector Nat 12 := #v[0, 11, 31, 14, 29, 2, 7, 30, 8, 1, 1, 8]

private def vertices65 : Vector code65.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code65.extra 4))⟩]

private def edges65 : List (code65.Vertex × code65.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code65.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code65.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code65.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code65.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code65.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inl 3)]

private def code66 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 2, 3].get⟩

private def adj66 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [8, 9, 11], [1, 6], [2, 5], [2, 8], [4, 7], [4, 10], [9, 11], [4, 10]]

private def witness66 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled66 : Vector Nat 12 := #v[0, 22, 62, 28, 49, 4, 14, 60, 56, 9, 1, 9]

private def vertices66 : Vector code66.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code66.extra 4))⟩]

private def edges66 : List (code66.Vertex × code66.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code66.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code66.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code66.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code66.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code66.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code66.extra 4))⟩, Sum.inl 3)]

private def code67 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 0, 4].get⟩

private def adj67 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 8, 11], [1, 6], [5, 7], [2, 6], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness67 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled67 : Vector Nat 12 := #v[0, 29, 65, 32, 58, 7, 10, 19, 16, 2, 2, 16]

private def vertices67 : Vector code67.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code67.extra 4))⟩]

private def edges67 : List (code67.Vertex × code67.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code67.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code67.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code67.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inl 3)]

private def code68 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 1, 3].get⟩

private def adj68 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [8, 9, 11], [1, 6], [5, 7], [2, 6], [2, 4], [4, 10], [9, 11], [4, 10]]

private def witness68 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (7, 4), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled68 : Vector Nat 12 := #v[0, 58, 130, 64, 98, 14, 20, 38, 112, 18, 2, 18]

private def vertices68 : Vector code68.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code68.extra 4))⟩]

private def edges68 : List (code68.Vertex × code68.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code68.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code68.extra 4))⟩, Sum.inl 3)]

private def code69 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 4, 0, 3].get⟩

private def adj69 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 9, 11], [1, 6], [5, 7], [6, 8], [2, 7], [4, 10], [9, 11], [4, 10]]

private def witness69 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled69 : Vector Nat 12 := #v[0, 34, 64, 34, 49, 10, 8, 14, 22, 9, 1, 9]

private def vertices69 : Vector code69.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code69.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code69.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code69.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code69.extra 4))⟩]

private def edges69 : List (code69.Vertex × code69.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code69.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code69.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code69.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code69.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code69.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code69.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code69.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code69.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 290, 561, 820],
  [16, 289, 290, 562, 819],
  [16, 289, 291, 560, 820],
  [16, 289, 291, 561, 819],
  [16, 289, 292, 560, 819]
]

macro "mostafaReplayScoreK4From0065To0070" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code65 adj65 witness65 scaled65 1 vertices65 edges65 [16, 289, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code66 adj66 witness66 scaled66 2 vertices66 edges66 [16, 289, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code67 adj67 witness67 scaled67 2 vertices67 edges67 [16, 289, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code68 adj68 witness68 scaled68 4 vertices68 edges68 [16, 289, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code69 adj69 witness69 scaled69 2 vertices69 edges69 [16, 289, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0065To0070
