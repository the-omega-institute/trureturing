/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0535To0540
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

namespace ScoreK4From0535To0540

private def code535 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 3, 3].get⟩

private def adj535 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 7, 9], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [3, 8]]

private def witness535 : Vector (Vector (Nat × Nat) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (4, 2), (2, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled535 : Vector Nat 10 := #v[0, 96, 74, 74, 14, 2, 14, 14, 2, 14]

private def vertices535 : Vector code535.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code535.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code535.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code535.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code535.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code535.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code535.extra 4))⟩]

private def edges535 : List (code535.Vertex × code535.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code535.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code535.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code535.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code535.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code535.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code535.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code535.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code535.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code535.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code535.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code535.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code535.extra 4))⟩, Sum.inl 3)]

private def code536 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 3, 4].get⟩

private def adj536 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 7, 10], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [3, 9]]

private def witness536 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled536 : Vector Nat 11 := #v[0, 58, 43, 50, 8, 1, 8, 14, 2, 2, 14]

private def vertices536 : Vector code536.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code536.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code536.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code536.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code536.extra 4))⟩]

private def edges536 : List (code536.Vertex × code536.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code536.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code536.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code536.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code536.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code536.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code536.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code536.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code536.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code536.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code536.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code536.extra 4))⟩, Sum.inl 3)]

private def code537 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 3, 3].get⟩

private def adj537 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 8, 10], [1, 3], [2, 6], [5, 7], [2, 6], [3, 9], [8, 10], [3, 9]]

private def witness537 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 2), (5, 1)], #v[(4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 4), (6, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 4), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled537 : Vector Nat 11 := #v[0, 116, 86, 86, 96, 16, 2, 16, 16, 2, 16]

private def vertices537 : Vector code537.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code537.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code537.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code537.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code537.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code537.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code537.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code537.extra 4))⟩]

private def edges537 : List (code537.Vertex × code537.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code537.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code537.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code537.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code537.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code537.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code537.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code537.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code537.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code537.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code537.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code537.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code537.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code537.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code537.extra 4))⟩, Sum.inl 3)]

private def code538 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 3, 3].get⟩

private def adj538 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 8, 10], [3, 6], [5, 7], [3, 6], [4, 9], [8, 10], [4, 9]]

private def witness538 : Vector (Vector (Nat × Nat) 11) 11 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (4, 2), (2, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled538 : Vector Nat 11 := #v[0, 36, 128, 86, 86, 16, 2, 16, 16, 2, 16]

private def vertices538 : Vector code538.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code538.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code538.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code538.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code538.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code538.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code538.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code538.extra 4))⟩]

private def edges538 : List (code538.Vertex × code538.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code538.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code538.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code538.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code538.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code538.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code538.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code538.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code538.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code538.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code538.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code538.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code538.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code538.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code538.extra 4))⟩, Sum.inl 3)]

private def code539 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 3, 5].get⟩

private def adj539 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 7, 11], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness539 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 4), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled539 : Vector Nat 12 := #v[0, 136, 98, 128, 18, 2, 18, 44, 20, 8, 20, 44]

private def vertices539 : Vector code539.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code539.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code539.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code539.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code539.extra 4))⟩]

private def edges539 : List (code539.Vertex × code539.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code539.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code539.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code539.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code539.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code539.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code539.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code539.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code539.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code539.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code539.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code539.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code539.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 304, 547, 819],
  [16, 288, 304, 547, 820],
  [16, 288, 305, 547, 819],
  [17, 288, 304, 547, 819],
  [16, 288, 304, 547, 821]
]

macro "mostafaReplayScoreK4From0535To0540" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code535 adj535 witness535 scaled535 4 vertices535 edges535 [16, 288, 304, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code536 adj536 witness536 scaled536 2 vertices536 edges536 [16, 288, 304, 547, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code537 adj537 witness537 scaled537 4 vertices537 edges537 [16, 288, 305, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code538 adj538 witness538 scaled538 4 vertices538 edges538 [17, 288, 304, 547, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code539 adj539 witness539 scaled539 4 vertices539 edges539 [16, 288, 304, 547, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0535To0540
