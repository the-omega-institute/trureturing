/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At972N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 972 through 983. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At972N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code972 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 0, 2].get⟩

private def adj972 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 6, 10], [2, 4], [4, 8, 11], [3, 9], [2, 6], [2, 7], [4, 11], [6, 10]]

private def witness972 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 2), (5, 1), (3, 2), (4, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 2), (3, 2), (1, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1)]]

private def scaled972 : Vector Nat 12 := #v[0, 20, 62, 36, 20, 24, 20, 48, 24, 56, 2, 2]

private def vertices972 : Vector code972.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code972.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code972.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code972.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code972.extra 4))⟩]

private def edges972 : List (code972.Vertex × code972.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code972.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code972.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code972.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code972.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code972.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code972.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code972.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code972.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code972.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code972.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code972.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code972.extra 4))⟩, Sum.inl 3)]

private def code973 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 1, 1].get⟩

private def adj973 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 10, 11], [2, 4], [8, 10, 11], [3, 9], [2, 6], [2, 7], [4, 6], [4, 6]]

private def witness973 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 2), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 2), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 2), (6, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1), (3, 3), (3, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 2), (3, 3), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 2), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 3), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (4, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (0, 1), (2, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (2, 2), (0, 1)]]

private def scaled973 : Vector Nat 12 := #v[0, 60, 190, 108, 55, 74, 55, 144, 74, 168, 7, 7]

private def vertices973 : Vector code973.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code973.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code973.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code973.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code973.extra 4))⟩]

private def edges973 : List (code973.Vertex × code973.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code973.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code973.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code973.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code973.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code973.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code973.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code973.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code973.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code973.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code973.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code973.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code973.extra 4))⟩, Sum.inl 3)]

private def code974 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 2, 0, 1].get⟩

private def adj974 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 11], [2, 4], [4, 9, 11], [3, 10], [2, 9], [6, 8], [2, 7], [4, 6]]

private def witness974 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 2), (3, 1), (6, 1), (7, 1), (4, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 2), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (0, 1), (5, 2), (2, 1), (1, 1), (4, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (0, 1)]]

private def scaled974 : Vector Nat 12 := #v[0, 20, 64, 36, 23, 31, 8, 48, 19, 11, 56, 0]

private def vertices974 : Vector code974.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code974.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code974.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code974.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code974.extra 4))⟩]

private def edges974 : List (code974.Vertex × code974.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code974.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code974.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code974.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code974.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code974.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code974.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code974.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code974.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code974.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code974.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code974.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code974.extra 4))⟩, Sum.inl 3)]

private def code975 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 0, 3].get⟩

private def adj975 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 8], [1, 6], [2, 5, 9], [2, 4, 11], [3, 7], [6, 8], [2, 7], [4, 10], [9, 11], [5, 10]]

private def witness975 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (5, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (2, 1), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled975 : Vector Nat 12 := #v[0, 20, 60, 36, 23, 23, 48, 56, 60, 9, 2, 9]

private def vertices975 : Vector code975.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code975.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code975.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code975.extra 4))⟩]

private def edges975 : List (code975.Vertex × code975.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code975.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code975.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code975.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code975.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code975.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code975.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code975.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code975.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code975.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code975.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code975.extra 4))⟩, Sum.inl 3)]

private def code976 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 1, 2].get⟩

private def adj976 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 9], [1, 6], [2, 8, 10], [2, 8, 11], [3, 7], [6, 9], [4, 5], [2, 7], [4, 11], [5, 10]]

private def witness976 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 2), (5, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 2), (4, 1), (7, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 2), (3, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 2), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (0, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 2), (1, 1), (4, 1), (4, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (1, 1), (5, 2), (4, 2), (0, 1), (3, 2), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled976 : Vector Nat 12 := #v[0, 20, 61, 36, 23, 23, 48, 56, 1, 60, 2, 2]

private def vertices976 : Vector code976.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code976.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code976.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code976.extra 4))⟩]

private def edges976 : List (code976.Vertex × code976.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code976.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code976.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code976.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code976.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code976.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code976.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code976.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code976.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code976.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code976.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code976.extra 4))⟩, Sum.inl 3)]

private def code977 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 0, 2].get⟩

private def adj977 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 7, 11], [3, 8], [2, 5], [6, 9], [2, 8], [4, 11], [5, 10]]

private def witness977 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 2), (3, 1), (7, 1), (4, 1), (5, 1), (8, 1), (9, 3)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 2), (2, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 3)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 2), (1, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 3)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (0, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (0, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 3)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 3), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (1, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 3)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 2), (5, 1), (3, 3), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(9, 3), (8, 3), (3, 3), (7, 3), (2, 2), (1, 1), (6, 3), (2, 1), (5, 3), (4, 3), (1, 1), (0, 1)]]

private def scaled977 : Vector Nat 12 := #v[0, 60, 185, 108, 98, 44, 144, 35, 168, 180, 17, 5]

private def vertices977 : Vector code977.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code977.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code977.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code977.extra 4))⟩]

private def edges977 : List (code977.Vertex × code977.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code977.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code977.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code977.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code977.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code977.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code977.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code977.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code977.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code977.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code977.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code977.extra 4))⟩, Sum.inl 3)]

private def code978 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 1, 1].get⟩

private def adj978 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 9, 11], [7, 9, 11], [3, 8], [2, 5], [6, 10], [4, 5], [2, 8], [4, 5]]

private def witness978 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (8, 1), (5, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 2), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 2), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (5, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 2), (3, 1), (0, 1)]]

private def scaled978 : Vector Nat 12 := #v[0, 20, 62, 36, 29, 5, 48, 14, 56, 1, 60, 1]

private def vertices978 : Vector code978.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code978.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code978.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code978.extra 4))⟩]

private def edges978 : List (code978.Vertex × code978.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code978.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code978.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code978.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code978.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code978.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code978.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code978.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code978.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code978.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code978.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code978.extra 4))⟩, Sum.inl 3)]

private def code979 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 2, 0, 1].get⟩

private def adj979 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 11], [4, 8, 11], [3, 9], [2, 8], [5, 7], [6, 10], [2, 9], [4, 5]]

private def witness979 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (8, 1), (4, 1), (5, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (7, 1), (3, 1), (4, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (6, 1), (2, 1), (3, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (5, 1), (1, 1), (2, 1), (5, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (0, 1), (1, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (3, 2), (2, 1), (4, 1), (3, 1), (0, 1)]]

private def scaled979 : Vector Nat 12 := #v[0, 20, 63, 36, 29, 5, 48, 14, 3, 56, 60, 0]

private def vertices979 : Vector code979.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code979.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code979.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code979.extra 4))⟩]

private def edges979 : List (code979.Vertex × code979.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code979.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code979.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code979.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code979.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code979.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code979.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code979.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code979.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code979.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code979.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code979.extra 4))⟩, Sum.inl 3)]

private def code980 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 1, 0, 1].get⟩

private def adj980 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 11], [2, 4], [4, 8, 11], [3, 9], [2, 6], [7, 10], [2, 9], [4, 6]]

private def witness980 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (5, 1), (9, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (4, 1), (8, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 1), (7, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (4, 2), (0, 1)]]

private def scaled980 : Vector Nat 12 := #v[0, 20, 62, 36, 11, 21, 11, 48, 21, 56, 60, 0]

private def vertices980 : Vector code980.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code980.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code980.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code980.extra 4))⟩]

private def edges980 : List (code980.Vertex × code980.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code980.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code980.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code980.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code980.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code980.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code980.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code980.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code980.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code980.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code980.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code980.extra 4))⟩, Sum.inl 3)]

private def code981 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 0, 2].get⟩

private def adj981 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 11], [1, 6], [2, 5, 9], [2, 4, 10], [3, 7], [6, 8], [7, 11], [4, 10], [5, 9], [2, 8]]

private def witness981 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (5, 1), (9, 1), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (4, 1), (8, 1), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (3, 1), (7, 1), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 1), (6, 1), (6, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (5, 1), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 2), (6, 1), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 2), (1, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1)]]

private def scaled981 : Vector Nat 12 := #v[0, 20, 56, 36, 17, 17, 48, 56, 60, 1, 1, 60]

private def vertices981 : Vector code981.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code981.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code981.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code981.extra 0))⟩]

private def edges981 : List (code981.Vertex × code981.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code981.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code981.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code981.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code981.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code981.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code981.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code981.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code981.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code981.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code981.extra 4))⟩, Sum.inl 3)]

private def code982 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 1, 1].get⟩

private def adj982 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 11], [1, 6], [2, 8, 10], [2, 8, 10], [3, 7], [6, 9], [4, 5], [7, 11], [4, 5], [2, 9]]

private def witness982 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (9, 2), (5, 1), (9, 2), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (8, 2), (4, 1), (8, 2), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 2), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (7, 2), (3, 1), (7, 2), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 3), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 3), (0, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (6, 2), (2, 1), (6, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (5, 2), (1, 1), (5, 2), (2, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (1, 1), (6, 2), (5, 2), (0, 1), (4, 2), (2, 2), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 2), (0, 1), (4, 2), (1, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (1, 1), (6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (3, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (3, 2), (0, 1)]]

private def scaled982 : Vector Nat 12 := #v[0, 60, 170, 108, 51, 51, 144, 168, 2, 180, 2, 180]

private def vertices982 : Vector code982.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code982.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code982.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code982.extra 0))⟩]

private def edges982 : List (code982.Vertex × code982.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code982.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code982.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code982.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code982.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code982.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code982.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code982.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code982.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code982.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code982.extra 4))⟩, Sum.inl 3)]

private def code983 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 1, 0, 1].get⟩

private def adj983 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 11], [1, 6], [2, 5, 10], [4, 7, 10], [3, 8], [2, 5], [6, 9], [8, 11], [4, 5], [2, 9]]

private def witness983 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 2), (3, 1), (8, 1), (4, 1), (5, 1), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 2), (2, 1), (7, 1), (3, 1), (4, 1), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 2), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 2), (1, 1), (6, 1), (2, 1), (3, 1), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (2, 2), (4, 1), (3, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (1, 1), (3, 2)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (0, 1), (5, 1), (1, 1), (2, 1), (6, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 2), (1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (1, 1), (4, 1), (0, 1), (1, 1), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1)]]

private def scaled983 : Vector Nat 12 := #v[0, 20, 57, 36, 24, 3, 48, 8, 56, 60, 0, 60]

private def vertices983 : Vector code983.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code983.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code983.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code983.extra 0))⟩]

private def edges983 : List (code983.Vertex × code983.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code983.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code983.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code983.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code983.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code983.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code983.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code983.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code983.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code983.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code983.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice972" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 972 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 972).take 12 = [[20, 289, 305, 560, 562], [20, 289, 305, 561, 561], [20, 289, 306, 560, 561], [21, 288, 304, 560, 563], [21, 288, 304, 561, 562], [21, 288, 305, 560, 562], [21, 288, 305, 561, 561], [21, 288, 306, 560, 561], [21, 289, 305, 560, 561], [22, 288, 304, 560, 562], [22, 288, 304, 561, 561], [22, 288, 305, 560, 561]] from by decide +kernel) <|
        scoresOn_cons_of_compact code972 adj972 witness972 scaled972 2 vertices972 edges972 [20, 289, 305, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code973 adj973 witness973 scaled973 6 vertices973 edges973 [20, 289, 305, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code974 adj974 witness974 scaled974 2 vertices974 edges974 [20, 289, 306, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code975 adj975 witness975 scaled975 2 vertices975 edges975 [21, 288, 304, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code976 adj976 witness976 scaled976 2 vertices976 edges976 [21, 288, 304, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code977 adj977 witness977 scaled977 6 vertices977 edges977 [21, 288, 305, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code978 adj978 witness978 scaled978 2 vertices978 edges978 [21, 288, 305, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code979 adj979 witness979 scaled979 2 vertices979 edges979 [21, 288, 306, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code980 adj980 witness980 scaled980 2 vertices980 edges980 [21, 289, 305, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code981 adj981 witness981 scaled981 2 vertices981 edges981 [22, 288, 304, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code982 adj982 witness982 scaled982 6 vertices982 edges982 [22, 288, 304, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code983 adj983 witness983 scaled983 2 vertices983 edges983 [22, 288, 305, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At972N12Extra
