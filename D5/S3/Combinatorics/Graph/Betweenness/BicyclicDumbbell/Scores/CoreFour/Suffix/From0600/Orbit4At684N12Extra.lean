/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At684N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 684 through 695. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At684N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code684 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 1, 1].get⟩

private def adj684 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 8, 9], [7, 8, 9], [1, 5], [4, 6], [5, 7], [3, 6], [2, 3], [2, 3]]

private def witness684 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 3), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 3), (4, 3), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled684 : Vector Nat 10 := #v[0, 84, 69, 51, 42, 32, 30, 36, 20, 20]

private def vertices684 : Vector code684.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code684.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code684.extra 4))⟩]

private def edges684 : List (code684.Vertex × code684.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code684.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code684.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code684.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code684.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code684.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code684.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code684.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code684.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code684.extra 4))⟩, Sum.inl 3)]

private def code685 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 0, 1].get⟩

private def adj685 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 8, 9], [1, 5], [4, 6], [5, 7], [6, 8], [3, 7], [2, 3]]

private def witness685 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled685 : Vector Nat 10 := #v[0, 29, 22, 18, 16, 12, 10, 11, 14, 0]

private def vertices685 : Vector code685.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code685.extra 4))⟩]

private def edges685 : List (code685.Vertex × code685.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code685.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code685.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code685.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code685.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code685.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code685.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code685.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code685.extra 4))⟩, Sum.inl 3)]

private def code686 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 0, 4].get⟩

private def adj686 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 5, 9], [1, 4], [2, 7], [6, 8], [7, 9], [4, 8]]

private def witness686 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled686 : Vector Nat 10 := #v[0, 18, 25, 12, 25, 12, 12, 5, 5, 12]

private def vertices686 : Vector code686.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code686.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code686.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code686.extra 4))⟩]

private def edges686 : List (code686.Vertex × code686.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code686.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code686.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code686.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code686.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code686.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code686.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code686.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code686.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code686.extra 4))⟩, Sum.inl 3)]

private def code687 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 1, 3].get⟩

private def adj687 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [5, 6, 9], [1, 4], [2, 4], [2, 8], [7, 9], [4, 8]]

private def witness687 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 2), (4, 3), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled687 : Vector Nat 10 := #v[0, 64, 65, 41, 65, 41, 22, 26, 16, 26]

private def vertices687 : Vector code687.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code687.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code687.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code687.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code687.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code687.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code687.extra 4))⟩]

private def edges687 : List (code687.Vertex × code687.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code687.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code687.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code687.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code687.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code687.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code687.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code687.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code687.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code687.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code687.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code687.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code687.extra 4))⟩, Sum.inl 3)]

private def code688 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 2, 2].get⟩

private def adj688 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 7, 9], [1, 4], [2, 7], [4, 6], [2, 9], [4, 8]]

private def witness688 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled688 : Vector Nat 10 := #v[0, 22, 20, 14, 20, 14, 6, 6, 6, 6]

private def vertices688 : Vector code688.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code688.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code688.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code688.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code688.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code688.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code688.extra 4))⟩]

private def edges688 : List (code688.Vertex × code688.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code688.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code688.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code688.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code688.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code688.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code688.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code688.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code688.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code688.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code688.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code688.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code688.extra 4))⟩, Sum.inl 3)]

private def code689 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 0, 3].get⟩

private def adj689 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 6, 9], [1, 6], [4, 5], [2, 8], [7, 9], [4, 8]]

private def witness689 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled689 : Vector Nat 10 := #v[0, 21, 27, 18, 23, 9, 12, 8, 2, 6]

private def vertices689 : Vector code689.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code689.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code689.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code689.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code689.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code689.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code689.extra 4))⟩]

private def edges689 : List (code689.Vertex × code689.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code689.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code689.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code689.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code689.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code689.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code689.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code689.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code689.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code689.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code689.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code689.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code689.extra 4))⟩, Sum.inl 3)]

private def code690 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 1, 2].get⟩

private def adj690 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [6, 7, 9], [1, 6], [4, 5], [2, 4], [2, 9], [4, 8]]

private def witness690 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled690 : Vector Nat 10 := #v[0, 23, 21, 17, 17, 12, 13, 6, 6, 5]

private def vertices690 : Vector code690.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code690.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code690.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code690.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code690.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code690.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code690.extra 4))⟩]

private def edges690 : List (code690.Vertex × code690.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code690.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code690.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code690.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code690.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code690.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code690.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code690.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code690.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code690.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code690.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code690.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code690.extra 4))⟩, Sum.inl 3)]

private def code691 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 0, 2].get⟩

private def adj691 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 7, 9], [1, 6], [5, 7], [4, 6], [2, 9], [4, 8]]

private def witness691 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled691 : Vector Nat 10 := #v[0, 24, 25, 20, 20, 10, 10, 12, 4, 3]

private def vertices691 : Vector code691.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code691.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code691.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code691.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code691.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code691.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code691.extra 4))⟩]

private def edges691 : List (code691.Vertex × code691.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code691.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code691.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code691.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code691.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code691.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code691.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code691.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code691.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code691.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code691.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code691.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code691.extra 4))⟩, Sum.inl 3)]

private def code692 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 1, 1].get⟩

private def adj692 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [7, 8, 9], [1, 6], [5, 7], [4, 6], [2, 4], [2, 4]]

private def witness692 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 3), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(5, 3), (4, 3), (2, 2), (3, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(3, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 2), (4, 3), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled692 : Vector Nat 10 := #v[0, 76, 63, 58, 47, 38, 36, 38, 17, 17]

private def vertices692 : Vector code692.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code692.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code692.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code692.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code692.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code692.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code692.extra 4))⟩]

private def edges692 : List (code692.Vertex × code692.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code692.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code692.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code692.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code692.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code692.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code692.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code692.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code692.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code692.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code692.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code692.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code692.extra 4))⟩, Sum.inl 3)]

private def code693 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 0, 1].get⟩

private def adj693 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 8, 9], [1, 6], [5, 7], [6, 8], [4, 7], [2, 4]]

private def witness693 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled693 : Vector Nat 10 := #v[0, 27, 20, 20, 16, 14, 12, 12, 13, 0]

private def vertices693 : Vector code693.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code693.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code693.extra 4))⟩]

private def edges693 : List (code693.Vertex × code693.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code693.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code693.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code693.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code693.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code693.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code693.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code693.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code693.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code693.extra 4))⟩, Sum.inl 3)]

private def code694 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 0, 2].get⟩

private def adj694 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 7, 9], [2, 3], [1, 7], [4, 6], [2, 9], [4, 8]]

private def witness694 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 2), (4, 2), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled694 : Vector Nat 10 := #v[0, 22, 21, 14, 21, 16, 14, 16, 3, 3]

private def vertices694 : Vector code694.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code694.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code694.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code694.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code694.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code694.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code694.extra 4))⟩]

private def edges694 : List (code694.Vertex × code694.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code694.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code694.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code694.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code694.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code694.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code694.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code694.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code694.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code694.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code694.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code694.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code694.extra 4))⟩, Sum.inl 3)]

private def code695 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 1, 1].get⟩

private def adj695 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [7, 8, 9], [2, 3], [1, 7], [4, 6], [2, 4], [2, 4]]

private def witness695 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 2), (4, 3), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 3), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (3, 1), (1, 1), (4, 3), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled695 : Vector Nat 10 := #v[0, 72, 53, 46, 53, 48, 46, 48, 15, 15]

private def vertices695 : Vector code695.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code695.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code695.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code695.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code695.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code695.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code695.extra 4))⟩]

private def edges695 : List (code695.Vertex × code695.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code695.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code695.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code695.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code695.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code695.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code695.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code695.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code695.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code695.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code695.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code695.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code695.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice684" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 684 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 684).take 12 = [[16, 288, 308, 561, 561], [16, 288, 309, 560, 561], [16, 289, 305, 560, 564], [16, 289, 305, 561, 563], [16, 289, 305, 562, 562], [16, 289, 306, 560, 563], [16, 289, 306, 561, 562], [16, 289, 307, 560, 562], [16, 289, 307, 561, 561], [16, 289, 308, 560, 561], [16, 290, 306, 560, 562], [16, 290, 306, 561, 561]] from by decide +kernel) <|
        scoresOn_cons_of_compact code684 adj684 witness684 scaled684 6 vertices684 edges684 [16, 288, 308, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code685 adj685 witness685 scaled685 2 vertices685 edges685 [16, 288, 309, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code686 adj686 witness686 scaled686 2 vertices686 edges686 [16, 289, 305, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code687 adj687 witness687 scaled687 6 vertices687 edges687 [16, 289, 305, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code688 adj688 witness688 scaled688 2 vertices688 edges688 [16, 289, 305, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code689 adj689 witness689 scaled689 2 vertices689 edges689 [16, 289, 306, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code690 adj690 witness690 scaled690 2 vertices690 edges690 [16, 289, 306, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code691 adj691 witness691 scaled691 2 vertices691 edges691 [16, 289, 307, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code692 adj692 witness692 scaled692 6 vertices692 edges692 [16, 289, 307, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code693 adj693 witness693 scaled693 2 vertices693 edges693 [16, 289, 308, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code694 adj694 witness694 scaled694 2 vertices694 edges694 [16, 290, 306, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code695 adj695 witness695 scaled695 6 vertices695 edges695 [16, 290, 306, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At684N12Extra
