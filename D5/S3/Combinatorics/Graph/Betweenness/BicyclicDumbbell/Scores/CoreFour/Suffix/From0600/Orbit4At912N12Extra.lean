/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At912N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 912 through 923. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At912N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code912 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 0, 2].get⟩

private def adj912 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 10], [2, 3], [3, 9, 11], [2, 7], [6, 8], [7, 9], [5, 8], [3, 11], [5, 10]]

private def witness912 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled912 : Vector Nat 12 := #v[0, 60, 147, 116, 105, 86, 59, 47, 45, 51, 17, 11]

private def vertices912 : Vector code912.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code912.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code912.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code912.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code912.extra 4))⟩]

private def edges912 : List (code912.Vertex × code912.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code912.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code912.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code912.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code912.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code912.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code912.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code912.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code912.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code912.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code912.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code912.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code912.extra 4))⟩, Sum.inl 3)]

private def code913 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 1, 1].get⟩

private def adj913 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 11], [2, 3], [9, 10, 11], [2, 7], [6, 8], [7, 9], [5, 8], [3, 5], [3, 5]]

private def witness913 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled913 : Vector Nat 12 := #v[0, 20, 50, 31, 32, 19, 24, 20, 18, 16, 8, 8]

private def vertices913 : Vector code913.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code913.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code913.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code913.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code913.extra 4))⟩]

private def edges913 : List (code913.Vertex × code913.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code913.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code913.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code913.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code913.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code913.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code913.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code913.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code913.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code913.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code913.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code913.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code913.extra 4))⟩, Sum.inl 3)]

private def code914 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 5, 0, 1].get⟩

private def adj914 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 11], [2, 3], [3, 10, 11], [2, 7], [6, 8], [7, 9], [8, 10], [5, 9], [3, 5]]

private def witness914 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled914 : Vector Nat 12 := #v[0, 20, 51, 31, 33, 23, 25, 20, 17, 15, 17, 0]

private def vertices914 : Vector code914.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code914.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code914.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code914.extra 4))⟩]

private def edges914 : List (code914.Vertex × code914.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code914.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code914.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code914.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code914.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code914.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code914.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code914.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code914.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code914.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code914.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code914.extra 4))⟩, Sum.inl 3)]

private def code915 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 0, 3].get⟩

private def adj915 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 8, 11], [3, 4], [2, 8], [5, 7], [3, 10], [9, 11], [5, 10]]

private def witness915 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled915 : Vector Nat 12 := #v[0, 20, 42, 33, 23, 33, 25, 23, 25, 9, 2, 9]

private def vertices915 : Vector code915.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code915.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code915.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code915.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code915.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code915.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code915.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code915.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code915.extra 4))⟩]

private def edges915 : List (code915.Vertex × code915.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code915.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code915.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code915.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code915.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code915.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code915.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code915.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code915.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code915.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code915.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code915.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code915.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code915.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code915.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code915.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code915.extra 4))⟩, Sum.inl 3)]

private def code916 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 1, 2].get⟩

private def adj916 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 10], [2, 6], [8, 9, 11], [3, 4], [2, 8], [5, 7], [3, 5], [3, 11], [5, 10]]

private def witness916 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled916 : Vector Nat 12 := #v[0, 20, 45, 27, 25, 27, 25, 25, 25, 9, 6, 6]

private def vertices916 : Vector code916.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code916.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code916.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code916.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code916.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code916.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code916.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code916.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code916.extra 4))⟩]

private def edges916 : List (code916.Vertex × code916.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code916.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code916.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code916.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code916.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code916.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code916.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code916.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code916.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code916.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code916.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code916.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code916.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code916.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code916.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code916.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code916.extra 4))⟩, Sum.inl 3)]

private def code917 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 0, 2].get⟩

private def adj917 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 10], [2, 6], [3, 9, 11], [3, 4], [2, 8], [7, 9], [5, 8], [3, 11], [5, 10]]

private def witness917 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (5, 3), (2, 2), (4, 2), (1, 1), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled917 : Vector Nat 12 := #v[0, 60, 137, 100, 89, 82, 89, 63, 61, 61, 15, 11]

private def vertices917 : Vector code917.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code917.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code917.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code917.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code917.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code917.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code917.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code917.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code917.extra 4))⟩]

private def edges917 : List (code917.Vertex × code917.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code917.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code917.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code917.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code917.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code917.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code917.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code917.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code917.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code917.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code917.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code917.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code917.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code917.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code917.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code917.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code917.extra 4))⟩, Sum.inl 3)]

private def code918 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 1, 1].get⟩

private def adj918 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [6, 10, 11], [2, 6], [9, 10, 11], [3, 4], [2, 8], [7, 9], [5, 8], [3, 5], [3, 5]]

private def witness918 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 2), (4, 2), (0, 1), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (4, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled918 : Vector Nat 12 := #v[0, 20, 48, 27, 30, 19, 28, 24, 22, 20, 6, 6]

private def vertices918 : Vector code918.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code918.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code918.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code918.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code918.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code918.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code918.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code918.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code918.extra 4))⟩]

private def edges918 : List (code918.Vertex × code918.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code918.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code918.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code918.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code918.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code918.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code918.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code918.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code918.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code918.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code918.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code918.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code918.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code918.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code918.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code918.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code918.extra 4))⟩, Sum.inl 3)]

private def code919 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 4, 0, 1].get⟩

private def adj919 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 11], [2, 6], [3, 10, 11], [3, 4], [2, 8], [7, 9], [8, 10], [5, 9], [3, 5]]

private def witness919 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled919 : Vector Nat 12 := #v[0, 20, 49, 27, 31, 19, 29, 24, 21, 19, 17, 0]

private def vertices919 : Vector code919.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code919.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code919.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code919.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code919.extra 4))⟩]

private def edges919 : List (code919.Vertex × code919.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code919.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code919.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code919.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code919.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code919.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code919.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code919.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code919.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code919.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code919.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code919.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code919.extra 4))⟩, Sum.inl 3)]

private def code920 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 3, 0, 1].get⟩

private def adj920 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 8], [5, 7, 11], [2, 6], [3, 10, 11], [4, 7], [3, 6], [2, 9], [8, 10], [5, 9], [3, 5]]

private def witness920 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled920 : Vector Nat 12 := #v[0, 20, 48, 21, 27, 21, 25, 23, 27, 25, 23, 0]

private def vertices920 : Vector code920.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code920.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code920.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code920.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code920.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code920.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code920.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code920.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code920.extra 4))⟩]

private def edges920 : List (code920.Vertex × code920.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code920.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code920.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code920.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code920.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code920.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code920.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code920.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code920.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code920.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code920.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code920.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code920.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code920.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code920.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code920.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code920.extra 4))⟩, Sum.inl 3)]

private def code921 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 0, 6].get⟩

private def adj921 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6], [2, 4, 11], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness921 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled921 : Vector Nat 12 := #v[0, 20, 48, 36, 33, 33, 25, 17, 9, 9, 17, 25]

private def vertices921 : Vector code921.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code921.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code921.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code921.extra 4))⟩]

private def edges921 : List (code921.Vertex × code921.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code921.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code921.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code921.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code921.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code921.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code921.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code921.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code921.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code921.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code921.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inl 3)]

private def code922 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 1, 5].get⟩

private def adj922 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7], [2, 6, 11], [4, 5], [4, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness922 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 3), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled922 : Vector Nat 12 := #v[0, 60, 159, 108, 101, 101, 15, 63, 37, 24, 37, 63]

private def vertices922 : Vector code922.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code922.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code922.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code922.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code922.extra 4))⟩]

private def edges922 : List (code922.Vertex × code922.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code922.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code922.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code922.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code922.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code922.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code922.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code922.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code922.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code922.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code922.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code922.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inl 3)]

private def code923 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 2, 4].get⟩

private def adj923 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 7, 11], [4, 7], [5, 6], [4, 9], [8, 10], [9, 11], [5, 10]]

private def witness923 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled923 : Vector Nat 12 := #v[0, 20, 54, 36, 34, 34, 5, 5, 16, 7, 7, 16]

private def vertices923 : Vector code923.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code923.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code923.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code923.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code923.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code923.extra 4))⟩]

private def edges923 : List (code923.Vertex × code923.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code923.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code923.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code923.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code923.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code923.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code923.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code923.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code923.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code923.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code923.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code923.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code923.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice912" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 912 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 912).take 12 = [[17, 289, 308, 560, 562], [17, 289, 308, 561, 561], [17, 289, 309, 560, 561], [17, 290, 306, 560, 563], [17, 290, 306, 561, 562], [17, 290, 307, 560, 562], [17, 290, 307, 561, 561], [17, 290, 308, 560, 561], [17, 291, 307, 560, 561], [18, 288, 304, 560, 566], [18, 288, 304, 561, 565], [18, 288, 304, 562, 564]] from by decide +kernel) <|
        scoresOn_cons_of_compact code912 adj912 witness912 scaled912 6 vertices912 edges912 [17, 289, 308, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code913 adj913 witness913 scaled913 2 vertices913 edges913 [17, 289, 308, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code914 adj914 witness914 scaled914 2 vertices914 edges914 [17, 289, 309, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code915 adj915 witness915 scaled915 2 vertices915 edges915 [17, 290, 306, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code916 adj916 witness916 scaled916 2 vertices916 edges916 [17, 290, 306, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code917 adj917 witness917 scaled917 6 vertices917 edges917 [17, 290, 307, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code918 adj918 witness918 scaled918 2 vertices918 edges918 [17, 290, 307, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code919 adj919 witness919 scaled919 2 vertices919 edges919 [17, 290, 308, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code920 adj920 witness920 scaled920 2 vertices920 edges920 [17, 291, 307, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code921 adj921 witness921 scaled921 2 vertices921 edges921 [18, 288, 304, 560, 566]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code922 adj922 witness922 scaled922 6 vertices922 edges922 [18, 288, 304, 561, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code923 adj923 witness923 scaled923 2 vertices923 edges923 [18, 288, 304, 562, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At912N12Extra
