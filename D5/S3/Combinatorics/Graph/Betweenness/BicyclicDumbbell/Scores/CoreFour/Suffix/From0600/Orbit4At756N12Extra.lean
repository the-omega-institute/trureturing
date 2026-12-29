/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At756N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 756 through 767. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At756N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code756 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 2, 3].get⟩

private def adj756 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 7, 10], [1, 4], [2, 7], [4, 6], [2, 9], [8, 10], [4, 9]]

private def witness756 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled756 : Vector Nat 11 := #v[0, 26, 26, 17, 26, 17, 8, 8, 11, 8, 11]

private def vertices756 : Vector code756.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code756.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code756.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code756.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code756.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code756.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code756.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code756.extra 4))⟩]

private def edges756 : List (code756.Vertex × code756.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code756.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code756.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code756.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code756.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code756.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code756.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code756.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code756.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code756.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code756.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code756.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code756.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code756.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code756.extra 4))⟩, Sum.inl 3)]

private def code757 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 0, 4].get⟩

private def adj757 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 6, 10], [1, 6], [4, 5], [2, 8], [7, 9], [8, 10], [4, 9]]

private def witness757 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 3), (5, 3), (3, 2), (4, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled757 : Vector Nat 11 := #v[0, 71, 108, 64, 96, 31, 44, 44, 19, 17, 40]

private def vertices757 : Vector code757.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code757.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code757.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code757.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code757.extra 4))⟩]

private def edges757 : List (code757.Vertex × code757.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code757.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code757.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code757.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code757.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code757.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code757.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code757.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code757.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code757.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code757.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code757.extra 4))⟩, Sum.inl 3)]

private def code758 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 1, 3].get⟩

private def adj758 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [6, 7, 10], [1, 6], [4, 5], [2, 4], [2, 9], [8, 10], [4, 9]]

private def witness758 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled758 : Vector Nat 11 := #v[0, 26, 29, 20, 25, 14, 16, 10, 11, 6, 9]

private def vertices758 : Vector code758.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code758.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code758.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code758.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code758.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code758.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code758.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code758.extra 4))⟩]

private def edges758 : List (code758.Vertex × code758.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code758.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code758.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code758.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code758.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code758.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code758.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code758.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code758.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code758.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code758.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code758.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code758.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code758.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code758.extra 4))⟩, Sum.inl 3)]

private def code759 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 2, 2].get⟩

private def adj759 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 8, 10], [1, 6], [4, 5], [2, 8], [4, 7], [2, 10], [4, 9]]

private def witness759 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 3), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 2), (4, 3), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (4, 3), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled759 : Vector Nat 11 := #v[0, 82, 82, 62, 70, 46, 50, 28, 25, 28, 25]

private def vertices759 : Vector code759.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code759.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code759.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code759.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code759.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code759.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code759.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code759.extra 4))⟩]

private def edges759 : List (code759.Vertex × code759.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code759.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code759.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code759.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code759.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code759.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code759.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code759.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code759.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code759.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code759.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code759.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code759.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code759.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code759.extra 4))⟩, Sum.inl 3)]

private def code760 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 0, 3].get⟩

private def adj760 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 7, 10], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [4, 9]]

private def witness760 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled760 : Vector Nat 11 := #v[0, 27, 35, 25, 29, 10, 11, 15, 9, 2, 7]

private def vertices760 : Vector code760.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code760.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code760.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code760.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code760.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code760.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code760.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code760.extra 4))⟩]

private def edges760 : List (code760.Vertex × code760.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code760.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code760.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code760.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code760.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code760.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code760.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code760.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code760.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code760.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code760.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code760.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code760.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code760.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code760.extra 4))⟩, Sum.inl 3)]

private def code761 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 1, 2].get⟩

private def adj761 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [7, 8, 10], [1, 6], [5, 7], [4, 6], [2, 4], [2, 10], [4, 9]]

private def witness761 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled761 : Vector Nat 11 := #v[0, 29, 28, 24, 21, 14, 14, 16, 10, 8, 6]

private def vertices761 : Vector code761.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code761.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code761.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code761.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code761.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code761.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code761.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code761.extra 4))⟩]

private def edges761 : List (code761.Vertex × code761.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code761.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code761.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code761.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code761.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code761.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code761.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code761.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code761.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code761.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code761.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code761.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code761.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code761.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code761.extra 4))⟩, Sum.inl 3)]

private def code762 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 0, 2].get⟩

private def adj762 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 8, 10], [1, 6], [5, 7], [6, 8], [4, 7], [2, 10], [4, 9]]

private def witness762 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled762 : Vector Nat 11 := #v[0, 93, 95, 78, 80, 44, 38, 42, 51, 14, 11]

private def vertices762 : Vector code762.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code762.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code762.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code762.extra 4))⟩]

private def edges762 : List (code762.Vertex × code762.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code762.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code762.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code762.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code762.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code762.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code762.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code762.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code762.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code762.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code762.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code762.extra 4))⟩, Sum.inl 3)]

private def code763 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 1, 1].get⟩

private def adj763 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 9, 10], [1, 2], [8, 9, 10], [1, 6], [5, 7], [6, 8], [4, 7], [2, 4], [2, 4]]

private def witness763 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 2), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled763 : Vector Nat 11 := #v[0, 32, 25, 24, 19, 18, 16, 16, 16, 7, 7]

private def vertices763 : Vector code763.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code763.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code763.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code763.extra 4))⟩]

private def edges763 : List (code763.Vertex × code763.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code763.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code763.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code763.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code763.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code763.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code763.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code763.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code763.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code763.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code763.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code763.extra 4))⟩, Sum.inl 3)]

private def code764 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 0, 1].get⟩

private def adj764 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 9, 10], [1, 6], [5, 7], [6, 8], [7, 9], [4, 8], [2, 4]]

private def witness764 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled764 : Vector Nat 11 := #v[0, 33, 25, 25, 21, 19, 16, 15, 15, 17, 0]

private def vertices764 : Vector code764.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code764.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code764.extra 4))⟩]

private def edges764 : List (code764.Vertex × code764.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code764.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code764.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code764.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code764.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code764.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code764.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code764.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code764.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code764.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code764.extra 4))⟩, Sum.inl 3)]

private def code765 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 0, 3].get⟩

private def adj765 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 7, 10], [2, 3], [1, 7], [4, 6], [2, 9], [8, 10], [4, 9]]

private def witness765 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled765 : Vector Nat 11 := #v[0, 24, 30, 16, 30, 20, 16, 20, 8, 2, 8]

private def vertices765 : Vector code765.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code765.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code765.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code765.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code765.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code765.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code765.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code765.extra 4))⟩]

private def edges765 : List (code765.Vertex × code765.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code765.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code765.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code765.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code765.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code765.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code765.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code765.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code765.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code765.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code765.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code765.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code765.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code765.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code765.extra 4))⟩, Sum.inl 3)]

private def code766 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 1, 2].get⟩

private def adj766 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [7, 8, 10], [2, 3], [1, 7], [4, 6], [2, 4], [2, 10], [4, 9]]

private def witness766 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled766 : Vector Nat 11 := #v[0, 27, 24, 18, 24, 20, 18, 20, 9, 6, 6]

private def vertices766 : Vector code766.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code766.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code766.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code766.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code766.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code766.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code766.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code766.extra 4))⟩]

private def edges766 : List (code766.Vertex × code766.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code766.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code766.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code766.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code766.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code766.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code766.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code766.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code766.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code766.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code766.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code766.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code766.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code766.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code766.extra 4))⟩, Sum.inl 3)]

private def code767 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 0, 2].get⟩

private def adj767 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 8, 10], [2, 3], [1, 7], [6, 8], [4, 7], [2, 10], [4, 9]]

private def witness767 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 3), (5, 3), (2, 2), (4, 2), (1, 1), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled767 : Vector Nat 11 := #v[0, 83, 87, 64, 78, 70, 46, 50, 56, 13, 11]

private def vertices767 : Vector code767.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code767.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code767.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code767.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code767.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code767.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code767.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code767.extra 4))⟩]

private def edges767 : List (code767.Vertex × code767.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code767.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code767.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code767.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code767.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code767.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code767.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code767.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code767.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code767.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code767.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code767.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code767.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code767.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code767.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice756" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 756 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 756).take 12 = [[16, 289, 305, 562, 563], [16, 289, 306, 560, 564], [16, 289, 306, 561, 563], [16, 289, 306, 562, 562], [16, 289, 307, 560, 563], [16, 289, 307, 561, 562], [16, 289, 308, 560, 562], [16, 289, 308, 561, 561], [16, 289, 309, 560, 561], [16, 290, 306, 560, 563], [16, 290, 306, 561, 562], [16, 290, 307, 560, 562]] from by decide +kernel) <|
        scoresOn_cons_of_compact code756 adj756 witness756 scaled756 2 vertices756 edges756 [16, 289, 305, 562, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code757 adj757 witness757 scaled757 6 vertices757 edges757 [16, 289, 306, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code758 adj758 witness758 scaled758 2 vertices758 edges758 [16, 289, 306, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code759 adj759 witness759 scaled759 6 vertices759 edges759 [16, 289, 306, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code760 adj760 witness760 scaled760 2 vertices760 edges760 [16, 289, 307, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code761 adj761 witness761 scaled761 2 vertices761 edges761 [16, 289, 307, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code762 adj762 witness762 scaled762 6 vertices762 edges762 [16, 289, 308, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code763 adj763 witness763 scaled763 2 vertices763 edges763 [16, 289, 308, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code764 adj764 witness764 scaled764 2 vertices764 edges764 [16, 289, 309, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code765 adj765 witness765 scaled765 2 vertices765 edges765 [16, 290, 306, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code766 adj766 witness766 scaled766 2 vertices766 edges766 [16, 290, 306, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code767 adj767 witness767 scaled767 6 vertices767 edges767 [16, 290, 307, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At756N12Extra
