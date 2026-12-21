/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At804N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 804 through 815. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At804N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code804 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 1, 2].get⟩

private def adj804 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [7, 8, 10], [2, 7], [5, 6], [4, 5], [4, 10], [5, 9]]

private def witness804 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled804 : Vector Nat 11 := #v[0, 18, 48, 32, 33, 12, 13, 9, 7, 10, 4]

private def vertices804 : Vector code804.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code804.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code804.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code804.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code804.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code804.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code804.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code804.extra 4))⟩]

private def edges804 : List (code804.Vertex × code804.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code804.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code804.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code804.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code804.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code804.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code804.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code804.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code804.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code804.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code804.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code804.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code804.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code804.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code804.extra 4))⟩, Sum.inl 3)]

private def code805 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 0, 2].get⟩

private def adj805 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 8, 10], [2, 7], [6, 8], [5, 7], [4, 10], [5, 9]]

private def witness805 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (3, 1), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled805 : Vector Nat 11 := #v[0, 54, 150, 96, 107, 62, 41, 23, 24, 17, 8]

private def vertices805 : Vector code805.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code805.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code805.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code805.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code805.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code805.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code805.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code805.extra 4))⟩]

private def edges805 : List (code805.Vertex × code805.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code805.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code805.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code805.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code805.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code805.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code805.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code805.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code805.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code805.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code805.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code805.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code805.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code805.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code805.extra 4))⟩, Sum.inl 3)]

private def code806 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 1, 1].get⟩

private def adj806 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 10], [8, 9, 10], [2, 7], [6, 8], [5, 7], [4, 5], [4, 5]]

private def witness806 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled806 : Vector Nat 11 := #v[0, 18, 50, 32, 29, 11, 18, 12, 8, 6, 6]

private def vertices806 : Vector code806.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code806.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code806.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code806.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code806.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code806.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code806.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code806.extra 4))⟩]

private def edges806 : List (code806.Vertex × code806.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code806.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code806.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code806.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code806.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code806.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code806.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code806.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code806.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code806.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code806.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code806.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code806.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code806.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code806.extra 4))⟩, Sum.inl 3)]

private def code807 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 0, 1].get⟩

private def adj807 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 10], [4, 9, 10], [2, 7], [6, 8], [7, 9], [5, 8], [4, 5]]

private def witness807 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled807 : Vector Nat 11 := #v[0, 18, 51, 32, 29, 17, 19, 12, 7, 9, 0]

private def vertices807 : Vector code807.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code807.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code807.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code807.extra 4))⟩]

private def edges807 : List (code807.Vertex × code807.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code807.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code807.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code807.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code807.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code807.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code807.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code807.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code807.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code807.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code807.extra 4))⟩, Sum.inl 3)]

private def code808 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 0, 3].get⟩

private def adj808 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 7, 10], [2, 6], [4, 9], [8, 10], [6, 9]]

private def witness808 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled808 : Vector Nat 11 := #v[0, 18, 44, 32, 24, 20, 24, 20, 8, 2, 8]

private def vertices808 : Vector code808.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code808.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code808.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code808.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code808.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code808.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code808.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code808.extra 4))⟩]

private def edges808 : List (code808.Vertex × code808.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code808.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code808.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code808.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code808.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code808.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code808.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code808.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code808.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code808.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code808.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code808.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code808.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code808.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code808.extra 4))⟩, Sum.inl 3)]

private def code809 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 1, 2].get⟩

private def adj809 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [7, 8, 10], [2, 6], [4, 6], [4, 10], [6, 9]]

private def witness809 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 2), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled809 : Vector Nat 11 := #v[0, 18, 46, 32, 21, 21, 21, 21, 4, 4, 4]

private def vertices809 : Vector code809.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code809.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code809.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code809.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code809.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code809.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code809.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code809.extra 4))⟩]

private def edges809 : List (code809.Vertex × code809.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code809.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code809.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code809.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code809.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code809.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code809.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code809.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code809.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code809.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code809.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code809.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code809.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code809.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code809.extra 4))⟩, Sum.inl 3)]

private def code810 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 0, 2].get⟩

private def adj810 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 8, 10], [2, 8], [6, 7], [4, 10], [6, 9]]

private def witness810 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 2), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (4, 3), (5, 3), (2, 2), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled810 : Vector Nat 11 := #v[0, 54, 140, 96, 83, 81, 56, 47, 39, 14, 8]

private def vertices810 : Vector code810.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code810.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code810.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code810.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code810.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code810.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code810.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code810.extra 4))⟩]

private def edges810 : List (code810.Vertex × code810.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code810.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code810.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code810.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code810.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code810.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code810.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code810.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code810.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code810.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code810.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code810.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code810.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code810.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code810.extra 4))⟩, Sum.inl 3)]

private def code811 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 1, 1].get⟩

private def adj811 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 10], [2, 4], [8, 9, 10], [2, 8], [6, 7], [4, 6], [4, 6]]

private def witness811 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled811 : Vector Nat 11 := #v[0, 18, 48, 32, 23, 26, 11, 18, 14, 3, 3]

private def vertices811 : Vector code811.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code811.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code811.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code811.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code811.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code811.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code811.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code811.extra 4))⟩]

private def edges811 : List (code811.Vertex × code811.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code811.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code811.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code811.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code811.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code811.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code811.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code811.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code811.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code811.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code811.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code811.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code811.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code811.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code811.extra 4))⟩, Sum.inl 3)]

private def code812 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 0, 1].get⟩

private def adj812 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 10], [2, 4], [4, 9, 10], [2, 8], [7, 9], [6, 8], [4, 6]]

private def witness812 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled812 : Vector Nat 11 := #v[0, 18, 49, 32, 23, 27, 11, 18, 13, 9, 0]

private def vertices812 : Vector code812.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code812.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code812.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code812.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code812.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code812.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code812.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code812.extra 4))⟩]

private def edges812 : List (code812.Vertex × code812.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code812.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code812.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code812.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code812.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code812.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code812.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code812.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code812.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code812.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code812.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code812.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code812.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code812.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code812.extra 4))⟩, Sum.inl 3)]

private def code813 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 0, 1].get⟩

private def adj813 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 10], [2, 7], [4, 9, 10], [4, 5], [2, 9], [6, 8], [4, 6]]

private def witness813 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled813 : Vector Nat 11 := #v[0, 18, 48, 32, 14, 22, 14, 18, 22, 18, 0]

private def vertices813 : Vector code813.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code813.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code813.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code813.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code813.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code813.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code813.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code813.extra 4))⟩]

private def edges813 : List (code813.Vertex × code813.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code813.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code813.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code813.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code813.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code813.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code813.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code813.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code813.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code813.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code813.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code813.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code813.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code813.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code813.extra 4))⟩, Sum.inl 3)]

private def code814 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 0, 4].get⟩

private def adj814 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 5, 7], [2, 4, 10], [2, 3], [4, 8], [7, 9], [8, 10], [5, 9]]

private def witness814 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled814 : Vector Nat 11 := #v[0, 18, 48, 32, 24, 24, 42, 14, 4, 4, 14]

private def vertices814 : Vector code814.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code814.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code814.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code814.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code814.extra 4))⟩]

private def edges814 : List (code814.Vertex × code814.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code814.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code814.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code814.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code814.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code814.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code814.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code814.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code814.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code814.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code814.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inl 3)]

private def code815 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 1, 3].get⟩

private def adj815 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 8], [2, 7, 10], [2, 3], [4, 5], [4, 9], [8, 10], [5, 9]]

private def witness815 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (2, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 3), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (2, 1), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 3), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled815 : Vector Nat 11 := #v[0, 54, 151, 96, 73, 73, 126, 7, 26, 10, 26]

private def vertices815 : Vector code815.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code815.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code815.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code815.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code815.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code815.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code815.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code815.extra 4))⟩]

private def edges815 : List (code815.Vertex × code815.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code815.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code815.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code815.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code815.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code815.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code815.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code815.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code815.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code815.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code815.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code815.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code815.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code815.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code815.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice804" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 804 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 804).take 12 = [[18, 288, 306, 561, 562], [18, 288, 307, 560, 562], [18, 288, 307, 561, 561], [18, 288, 308, 560, 561], [18, 289, 305, 560, 563], [18, 289, 305, 561, 562], [18, 289, 306, 560, 562], [18, 289, 306, 561, 561], [18, 289, 307, 560, 561], [18, 290, 306, 560, 561], [19, 288, 304, 560, 564], [19, 288, 304, 561, 563]] from by decide +kernel) <|
        scoresOn_cons_of_compact code804 adj804 witness804 scaled804 2 vertices804 edges804 [18, 288, 306, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code805 adj805 witness805 scaled805 6 vertices805 edges805 [18, 288, 307, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code806 adj806 witness806 scaled806 2 vertices806 edges806 [18, 288, 307, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code807 adj807 witness807 scaled807 2 vertices807 edges807 [18, 288, 308, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code808 adj808 witness808 scaled808 2 vertices808 edges808 [18, 289, 305, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code809 adj809 witness809 scaled809 2 vertices809 edges809 [18, 289, 305, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code810 adj810 witness810 scaled810 6 vertices810 edges810 [18, 289, 306, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code811 adj811 witness811 scaled811 2 vertices811 edges811 [18, 289, 306, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code812 adj812 witness812 scaled812 2 vertices812 edges812 [18, 289, 307, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code813 adj813 witness813 scaled813 2 vertices813 edges813 [18, 290, 306, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code814 adj814 witness814 scaled814 2 vertices814 edges814 [19, 288, 304, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code815 adj815 witness815 scaled815 6 vertices815 edges815 [19, 288, 304, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At804N12Extra
