/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4RowsFrom0005To0035
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for 30 four-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK4From0005To0010

private def code5 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 0, 3].get⟩

private def adj5 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 7, 9], [1, 5], [4, 6], [2, 5], [3, 8], [7, 9], [3, 8]]

private def witness5 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled5 : Vector Nat 10 := #v[0, 26, 44, 37, 4, 2, 10, 7, 1, 7]

private def vertices5 : Vector code5.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code5.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code5.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code5.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code5.extra 4))⟩]

private def edges5 : List (code5.Vertex × code5.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code5.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code5.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code5.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code5.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code5.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code5.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code5.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inl 3)]

private def code6 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 0, 4].get⟩

private def adj6 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 4, 5], [1, 2], [2, 6, 9], [1, 2], [4, 7], [6, 8], [7, 9], [4, 8]]

private def witness6 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled6 : Vector Nat 10 := #v[0, 17, 41, 12, 42, 12, 12, 2, 2, 12]

private def vertices6 : Vector code6.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code6.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code6.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code6.extra 4))⟩]

private def edges6 : List (code6.Vertex × code6.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code6.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code6.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code6.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code6.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code6.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code6.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code6.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inl 3)]

private def code7 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 1, 3].get⟩

private def adj7 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [6, 7, 9], [1, 2], [2, 4], [4, 8], [7, 9], [4, 8]]

private def witness7 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 4), (6, 4), (4, 2), (5, 2), (2, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled7 : Vector Nat 10 := #v[0, 34, 82, 24, 74, 24, 80, 14, 2, 14]

private def vertices7 : Vector code7.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code7.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code7.extra 4))⟩]

private def edges7 : List (code7.Vertex × code7.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code7.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code7.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code7.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code7.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code7.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inl 3)]

private def code8 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 0, 3].get⟩

private def adj8 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 7, 9], [1, 6], [2, 5], [4, 8], [7, 9], [4, 8]]

private def witness8 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled8 : Vector Nat 10 := #v[0, 18, 42, 20, 37, 4, 10, 7, 1, 7]

private def vertices8 : Vector code8.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code8.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code8.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code8.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code8.extra 4))⟩]

private def edges8 : List (code8.Vertex × code8.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code8.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code8.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code8.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code8.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code8.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code8.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code8.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code8.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inl 3)]

private def code9 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 0, 4].get⟩

private def adj9 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 5], [3, 6, 9], [2, 3], [4, 7], [6, 8], [7, 9], [4, 8]]

private def witness9 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled9 : Vector Nat 10 := #v[0, 8, 14, 20, 21, 0, 6, 1, 1, 6]

private def vertices9 : Vector code9.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code9.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code9.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code9.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code9.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code9.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code9.extra 4))⟩]

private def edges9 : List (code9.Vertex × code9.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code9.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code9.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code9.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code9.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code9.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code9.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code9.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code9.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code9.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code9.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code9.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code9.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 291, 560, 819],
  [16, 289, 289, 560, 820],
  [16, 289, 289, 561, 819],
  [16, 289, 290, 560, 819],
  [17, 288, 289, 560, 820]
]

macro "mostafaReplayScoreK4From0005To0010" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code5 adj5 witness5 scaled5 2 vertices5 edges5 [16, 288, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code6 adj6 witness6 scaled6 2 vertices6 edges6 [16, 289, 289, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code7 adj7 witness7 scaled7 4 vertices7 edges7 [16, 289, 289, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code8 adj8 witness8 scaled8 2 vertices8 edges8 [16, 289, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code9 adj9 witness9 scaled9 1 vertices9 edges9 [17, 288, 289, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0005To0010

namespace ScoreK4From0010To0015

private def code10 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 1, 3].get⟩

private def adj10 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [6, 7, 9], [2, 3], [3, 4], [4, 8], [7, 9], [4, 8]]

private def witness10 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled10 : Vector Nat 10 := #v[0, 16, 28, 40, 37, 0, 40, 7, 1, 7]

private def vertices10 : Vector code10.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code10.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code10.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code10.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code10.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code10.extra 4))⟩]

private def edges10 : List (code10.Vertex × code10.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code10.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code10.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code10.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code10.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code10.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code10.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code10.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code10.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code10.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code10.extra 4))⟩, Sum.inl 3)]

private def code11 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 0, 3].get⟩

private def adj11 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 7, 9], [2, 6], [3, 5], [4, 8], [7, 9], [4, 8]]

private def witness11 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 2), (5, 4), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled11 : Vector Nat 10 := #v[0, 32, 66, 86, 74, 6, 10, 14, 2, 14]

private def vertices11 : Vector code11.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code11.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code11.extra 4))⟩]

private def edges11 : List (code11.Vertex × code11.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code11.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code11.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code11.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code11.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code11.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inl 3)]

private def code12 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 1, 1, 0, 3].get⟩

private def adj12 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 6], [2, 3], [3, 7, 9], [2, 3], [5, 8], [7, 9], [5, 8]]

private def witness12 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 4), (6, 4), (5, 4), (3, 2), (4, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled12 : Vector Nat 10 := #v[0, 32, 58, 82, 30, 74, 30, 14, 2, 14]

private def vertices12 : Vector code12.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code12.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code12.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code12.extra 4))⟩]

private def edges12 : List (code12.Vertex × code12.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code12.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code12.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code12.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code12.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code12.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code12.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inl 3)]

private def code13 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 0, 3].get⟩

private def adj13 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 6], [4, 7, 9], [2, 4], [5, 8], [7, 9], [5, 8]]

private def witness13 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled13 : Vector Nat 10 := #v[0, 16, 36, 28, 40, 37, 0, 7, 1, 7]

private def vertices13 : Vector code13.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code13.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code13.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code13.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code13.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code13.extra 4))⟩]

private def edges13 : List (code13.Vertex × code13.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code13.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code13.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code13.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code13.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code13.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code13.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code13.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code13.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code13.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code13.extra 4))⟩, Sum.inl 3)]

private def code14 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 0, 6].get⟩

private def adj14 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 4], [2, 5, 10], [1, 2], [3, 6], [5, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness14 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled14 : Vector Nat 11 := #v[0, 9, 21, 27, 0, 11, 7, 3, 3, 7, 11]

private def vertices14 : Vector code14.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code14.extra 4))⟩]

private def edges14 : List (code14.Vertex × code14.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code14.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code14.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code14.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code14.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code14.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code14.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [17, 288, 289, 561, 819],
  [17, 288, 290, 560, 819],
  [17, 289, 289, 560, 819],
  [18, 288, 289, 560, 819],
  [16, 288, 289, 560, 822]
]

macro "mostafaReplayScoreK4From0010To0015" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code10 adj10 witness10 scaled10 2 vertices10 edges10 [17, 288, 289, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code11 adj11 witness11 scaled11 4 vertices11 edges11 [17, 288, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code12 adj12 witness12 scaled12 4 vertices12 edges12 [17, 289, 289, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code13 adj13 witness13 scaled13 2 vertices13 edges13 [18, 288, 289, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code14 adj14 witness14 scaled14 1 vertices14 edges14 [16, 288, 289, 560, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0010To0015

namespace ScoreK4From0015To0020

private def code15 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 1, 5].get⟩

private def adj15 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 4, 5], [5, 6, 10], [1, 2], [2, 3], [3, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness15 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled15 : Vector Nat 11 := #v[0, 18, 42, 54, 0, 48, 19, 9, 4, 9, 19]

private def vertices15 : Vector code15.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code15.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code15.extra 4))⟩]

private def edges15 : List (code15.Vertex × code15.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code15.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code15.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code15.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code15.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code15.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code15.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code15.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code15.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inl 3)]

private def code16 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 2, 4].get⟩

private def adj16 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 4, 5], [6, 7, 10], [1, 2], [2, 6], [3, 5], [3, 8], [7, 9], [8, 10], [3, 9]]

private def witness16 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled16 : Vector Nat 11 := #v[0, 9, 21, 25, 0, 24, 25, 7, 1, 1, 7]

private def vertices16 : Vector code16.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code16.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code16.extra 4))⟩]

private def edges16 : List (code16.Vertex × code16.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code16.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code16.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code16.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code16.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code16.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code16.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code16.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inl 3)]

private def code17 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 3, 3].get⟩

private def adj17 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 4, 5], [7, 8, 10], [1, 2], [2, 6], [5, 7], [3, 6], [3, 9], [8, 10], [3, 9]]

private def witness17 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (2, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled17 : Vector Nat 11 := #v[0, 18, 42, 43, 0, 48, 50, 48, 8, 1, 8]

private def vertices17 : Vector code17.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code17.extra 4))⟩]

private def edges17 : List (code17.Vertex × code17.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code17.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code17.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code17.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code17.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code17.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code17.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code17.extra 4))⟩, Sum.inl 3)]

private def code18 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 0, 5].get⟩

private def adj18 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 6, 10], [1, 5], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness18 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled18 : Vector Nat 11 := #v[0, 50, 100, 108, 4, 14, 38, 18, 8, 18, 38]

private def vertices18 : Vector code18.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code18.extra 4))⟩]

private def edges18 : List (code18.Vertex × code18.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code18.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inl 3)]

private def code19 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 1, 4].get⟩

private def adj19 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 5, 6], [6, 7, 10], [1, 5], [2, 4], [2, 3], [3, 8], [7, 9], [8, 10], [3, 9]]

private def witness19 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled19 : Vector Nat 11 := #v[0, 25, 50, 50, 2, 7, 50, 14, 2, 2, 14]

private def vertices19 : Vector code19.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code19.extra 4))⟩]

private def edges19 : List (code19.Vertex × code19.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code19.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code19.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code19.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code19.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code19.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code19.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code19.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 289, 561, 821],
  [16, 288, 289, 562, 820],
  [16, 288, 289, 563, 819],
  [16, 288, 290, 560, 821],
  [16, 288, 290, 561, 820]
]

macro "mostafaReplayScoreK4From0015To0020" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code15 adj15 witness15 scaled15 2 vertices15 edges15 [16, 288, 289, 561, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code16 adj16 witness16 scaled16 1 vertices16 edges16 [16, 288, 289, 562, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code17 adj17 witness17 scaled17 2 vertices17 edges17 [16, 288, 289, 563, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code18 adj18 witness18 scaled18 4 vertices18 edges18 [16, 288, 290, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code19 adj19 witness19 scaled19 2 vertices19 edges19 [16, 288, 290, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0015To0020

namespace ScoreK4From0020To0025

private def code20 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 2, 2, 3].get⟩

private def adj20 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 5, 6], [7, 8, 10], [1, 5], [2, 4], [2, 7], [3, 6], [3, 9], [8, 10], [3, 9]]

private def witness20 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled20 : Vector Nat 11 := #v[0, 50, 100, 86, 4, 14, 100, 96, 16, 2, 16]

private def vertices20 : Vector code20.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code20.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code20.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code20.extra 4))⟩]

private def edges20 : List (code20.Vertex × code20.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code20.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code20.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code20.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code20.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code20.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code20.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code20.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code20.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code20.extra 4))⟩, Sum.inl 3)]

private def code21 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 0, 4].get⟩

private def adj21 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 7, 10], [1, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [3, 9]]

private def witness21 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled21 : Vector Nat 11 := #v[0, 15, 27, 25, 2, 1, 6, 7, 1, 1, 7]

private def vertices21 : Vector code21.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code21.extra 4))⟩]

private def edges21 : List (code21.Vertex × code21.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code21.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code21.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code21.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code21.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code21.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code21.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code21.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inl 3)]

private def code22 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 3, 1, 3].get⟩

private def adj22 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 6, 7], [7, 8, 10], [1, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [3, 9]]

private def witness22 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (6, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled22 : Vector Nat 11 := #v[0, 30, 54, 43, 4, 2, 12, 48, 8, 1, 8]

private def vertices22 : Vector code22.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code22.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code22.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code22.extra 4))⟩]

private def edges22 : List (code22.Vertex × code22.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code22.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code22.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code22.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code22.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code22.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code22.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code22.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code22.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code22.extra 4))⟩, Sum.inl 3)]

private def code23 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 4, 0, 3].get⟩

private def adj23 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 8, 10], [1, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [3, 9]]

private def witness23 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled23 : Vector Nat 11 := #v[0, 68, 110, 86, 22, 10, 16, 34, 16, 2, 16]

private def vertices23 : Vector code23.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code23.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code23.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code23.extra 4))⟩]

private def edges23 : List (code23.Vertex × code23.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code23.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code23.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code23.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code23.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code23.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code23.extra 4))⟩, Sum.inl 3)]

private def code24 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 0, 5].get⟩

private def adj24 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 5], [1, 2], [2, 6, 10], [1, 2], [4, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness24 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (2, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 4), (6, 4), (4, 2), (5, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled24 : Vector Nat 11 := #v[0, 38, 98, 28, 108, 28, 38, 18, 8, 18, 38]

private def vertices24 : Vector code24.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code24.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code24.extra 4))⟩]

private def edges24 : List (code24.Vertex × code24.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code24.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code24.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code24.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code24.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code24.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code24.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code24.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code24.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 290, 562, 819],
  [16, 288, 291, 560, 820],
  [16, 288, 291, 561, 819],
  [16, 288, 292, 560, 819],
  [16, 289, 289, 560, 821]
]

macro "mostafaReplayScoreK4From0020To0025" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code20 adj20 witness20 scaled20 4 vertices20 edges20 [16, 288, 290, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code21 adj21 witness21 scaled21 1 vertices21 edges21 [16, 288, 291, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code22 adj22 witness22 scaled22 2 vertices22 edges22 [16, 288, 291, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code23 adj23 witness23 scaled23 4 vertices23 edges23 [16, 288, 292, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code24 adj24 witness24 scaled24 4 vertices24 edges24 [16, 289, 289, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0020To0025

namespace ScoreK4From0025To0030

private def code25 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 1, 4].get⟩

private def adj25 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [6, 7, 10], [1, 2], [2, 4], [4, 8], [7, 9], [8, 10], [4, 9]]

private def witness25 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled25 : Vector Nat 11 := #v[0, 19, 49, 14, 50, 14, 50, 14, 2, 2, 14]

private def vertices25 : Vector code25.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code25.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code25.extra 4))⟩]

private def edges25 : List (code25.Vertex × code25.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code25.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code25.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code25.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code25.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code25.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code25.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code25.extra 4))⟩, Sum.inl 3)]

private def code26 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 2, 3].get⟩

private def adj26 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [7, 8, 10], [1, 2], [2, 7], [4, 6], [4, 9], [8, 10], [4, 9]]

private def witness26 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (5, 2), (6, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled26 : Vector Nat 11 := #v[0, 38, 98, 28, 86, 28, 100, 96, 16, 2, 16]

private def vertices26 : Vector code26.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code26.extra 4))⟩]

private def edges26 : List (code26.Vertex × code26.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code26.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code26.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code26.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code26.extra 4))⟩, Sum.inl 3)]

private def code27 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 0, 4].get⟩

private def adj27 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 7, 10], [1, 6], [2, 5], [4, 8], [7, 9], [8, 10], [4, 9]]

private def witness27 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled27 : Vector Nat 11 := #v[0, 10, 26, 12, 25, 2, 6, 7, 1, 1, 7]

private def vertices27 : Vector code27.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code27.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code27.extra 4))⟩]

private def edges27 : List (code27.Vertex × code27.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code27.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code27.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code27.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inl 3)]

private def code28 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 1, 3].get⟩

private def adj28 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [7, 8, 10], [1, 6], [2, 5], [2, 4], [4, 9], [8, 10], [4, 9]]

private def witness28 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled28 : Vector Nat 11 := #v[0, 20, 52, 24, 43, 4, 12, 48, 8, 1, 8]

private def vertices28 : Vector code28.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code28.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code28.extra 4))⟩]

private def edges28 : List (code28.Vertex × code28.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code28.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code28.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code28.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code28.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code28.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inl 3)]

private def code29 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 3, 0, 3].get⟩

private def adj29 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 8, 10], [1, 6], [5, 7], [2, 6], [4, 9], [8, 10], [4, 9]]

private def witness29 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled29 : Vector Nat 11 := #v[0, 52, 106, 54, 86, 14, 18, 32, 16, 2, 16]

private def vertices29 : Vector code29.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code29.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code29.extra 4))⟩]

private def edges29 : List (code29.Vertex × code29.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code29.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code29.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code29.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code29.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code29.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 289, 289, 561, 820],
  [16, 289, 289, 562, 819],
  [16, 289, 290, 560, 820],
  [16, 289, 290, 561, 819],
  [16, 289, 291, 560, 819]
]

macro "mostafaReplayScoreK4From0025To0030" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code25 adj25 witness25 scaled25 2 vertices25 edges25 [16, 289, 289, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code26 adj26 witness26 scaled26 4 vertices26 edges26 [16, 289, 289, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code27 adj27 witness27 scaled27 1 vertices27 edges27 [16, 289, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code28 adj28 witness28 scaled28 2 vertices28 edges28 [16, 289, 290, 561, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code29 adj29 witness29 scaled29 4 vertices29 edges29 [16, 289, 291, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0025To0030

namespace ScoreK4From0030To0035

private def code30 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 0, 3].get⟩

private def adj30 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [4, 5, 7], [1, 5], [2, 8, 10], [2, 3], [1, 7], [2, 6], [4, 9], [8, 10], [4, 9]]

private def witness30 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 4), (6, 4), (3, 2), (5, 2), (2, 2), (4, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled30 : Vector Nat 11 := #v[0, 44, 104, 30, 86, 42, 30, 42, 16, 2, 16]

private def vertices30 : Vector code30.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code30.extra 4))⟩]

private def edges30 : List (code30.Vertex × code30.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code30.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code30.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code30.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code30.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code30.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code30.extra 4))⟩, Sum.inl 3)]

private def code31 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 0, 5].get⟩

private def adj31 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 5], [3, 6, 10], [2, 3], [4, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness31 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled31 : Vector Nat 11 := #v[0, 18, 32, 48, 54, 0, 19, 9, 4, 9, 19]

private def vertices31 : Vector code31.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code31.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code31.extra 4))⟩]

private def edges31 : List (code31.Vertex × code31.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code31.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code31.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inl 3)]

private def code32 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 1, 4].get⟩

private def adj32 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [6, 7, 10], [2, 3], [3, 4], [4, 8], [7, 9], [8, 10], [4, 9]]

private def witness32 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled32 : Vector Nat 11 := #v[0, 9, 16, 24, 25, 0, 25, 7, 1, 1, 7]

private def vertices32 : Vector code32.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code32.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code32.extra 4))⟩]

private def edges32 : List (code32.Vertex × code32.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code32.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code32.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code32.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code32.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code32.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code32.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code32.extra 4))⟩, Sum.inl 3)]

private def code33 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 1, 2, 3].get⟩

private def adj33 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 5, 6], [7, 8, 10], [2, 3], [3, 7], [4, 6], [4, 9], [8, 10], [4, 9]]

private def witness33 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled33 : Vector Nat 11 := #v[0, 18, 32, 48, 43, 0, 50, 48, 8, 1, 8]

private def vertices33 : Vector code33.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code33.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code33.extra 4))⟩]

private def edges33 : List (code33.Vertex × code33.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code33.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code33.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code33.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code33.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inl 3)]

private def code34 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 0, 4].get⟩

private def adj34 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 7, 10], [2, 6], [3, 5], [4, 8], [7, 9], [8, 10], [4, 9]]

private def witness34 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled34 : Vector Nat 11 := #v[0, 18, 38, 53, 50, 3, 6, 14, 2, 2, 14]

private def vertices34 : Vector code34.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code34.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code34.extra 4))⟩]

private def edges34 : List (code34.Vertex × code34.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code34.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code34.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code34.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code34.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 290, 290, 560, 819],
  [17, 288, 289, 560, 821],
  [17, 288, 289, 561, 820],
  [17, 288, 289, 562, 819],
  [17, 288, 290, 560, 820]
]

macro "mostafaReplayScoreK4From0030To0035" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code30 adj30 witness30 scaled30 4 vertices30 edges30 [16, 290, 290, 560, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code31 adj31 witness31 scaled31 2 vertices31 edges31 [17, 288, 289, 560, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code32 adj32 witness32 scaled32 1 vertices32 edges32 [17, 288, 289, 561, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code33 adj33 witness33 scaled33 2 vertices33 edges33 [17, 288, 289, 562, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code34 adj34 witness34 scaled34 2 vertices34 edges34 [17, 288, 290, 560, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0030To0035
