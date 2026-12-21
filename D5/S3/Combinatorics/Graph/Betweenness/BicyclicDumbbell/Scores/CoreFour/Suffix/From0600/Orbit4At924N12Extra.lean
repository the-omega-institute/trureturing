/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At924N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 924 through 935. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At924N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code924 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 3, 3].get⟩

private def adj924 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 9], [2, 8, 11], [4, 7], [6, 8], [5, 7], [4, 10], [9, 11], [5, 10]]

private def witness924 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled924 : Vector Nat 12 := #v[0, 60, 166, 108, 107, 107, 32, 16, 32, 32, 16, 32]

private def vertices924 : Vector code924.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code924.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code924.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code924.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code924.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code924.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code924.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code924.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code924.extra 4))⟩]

private def edges924 : List (code924.Vertex × code924.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code924.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code924.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code924.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code924.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code924.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code924.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code924.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code924.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code924.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code924.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code924.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code924.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code924.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code924.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code924.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code924.extra 4))⟩, Sum.inl 3)]

private def code925 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 0, 5].get⟩

private def adj925 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 6, 11], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness925 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled925 : Vector Nat 12 := #v[0, 20, 51, 36, 46, 31, 12, 24, 14, 6, 8, 18]

private def vertices925 : Vector code925.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code925.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code925.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code925.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code925.extra 4))⟩]

private def edges925 : List (code925.Vertex × code925.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code925.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code925.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code925.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code925.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code925.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code925.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code925.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code925.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code925.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code925.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code925.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inl 3)]

private def code926 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 1, 4].get⟩

private def adj926 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [6, 7, 11], [2, 5], [4, 5], [4, 9], [8, 10], [9, 11], [5, 10]]

private def witness926 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled926 : Vector Nat 12 := #v[0, 20, 53, 36, 37, 25, 20, 6, 19, 10, 7, 13]

private def vertices926 : Vector code926.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code926.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code926.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code926.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code926.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code926.extra 4))⟩]

private def edges926 : List (code926.Vertex × code926.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code926.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code926.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code926.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code926.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code926.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code926.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code926.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code926.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code926.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code926.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code926.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code926.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inl 3)]

private def code927 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 2, 3].get⟩

private def adj927 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 8, 11], [2, 5], [4, 8], [5, 7], [4, 10], [9, 11], [5, 10]]

private def witness927 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled927 : Vector Nat 12 := #v[0, 20, 54, 36, 37, 25, 21, 9, 6, 14, 6, 8]

private def vertices927 : Vector code927.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code927.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code927.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code927.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code927.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code927.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code927.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code927.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code927.extra 4))⟩]

private def edges927 : List (code927.Vertex × code927.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code927.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code927.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code927.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code927.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code927.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code927.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code927.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code927.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code927.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code927.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code927.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code927.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code927.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code927.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code927.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code927.extra 4))⟩, Sum.inl 3)]

private def code928 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 0, 4].get⟩

private def adj928 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 7, 11], [2, 7], [5, 6], [4, 9], [8, 10], [9, 11], [5, 10]]

private def witness928 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled928 : Vector Nat 12 := #v[0, 20, 54, 36, 51, 30, 8, 6, 19, 8, 5, 13]

private def vertices928 : Vector code928.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code928.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code928.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code928.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code928.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code928.extra 4))⟩]

private def edges928 : List (code928.Vertex × code928.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code928.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code928.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code928.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code928.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code928.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code928.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code928.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code928.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code928.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code928.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code928.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code928.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inl 3)]

private def code929 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 1, 3].get⟩

private def adj929 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [7, 8, 11], [2, 7], [5, 6], [4, 5], [4, 10], [9, 11], [5, 10]]

private def witness929 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (3, 1), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (4, 3), (5, 3), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled929 : Vector Nat 12 := #v[0, 60, 167, 108, 128, 65, 49, 38, 37, 47, 22, 23]

private def vertices929 : Vector code929.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code929.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code929.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code929.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code929.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code929.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code929.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code929.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code929.extra 4))⟩]

private def edges929 : List (code929.Vertex × code929.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code929.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code929.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code929.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code929.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code929.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code929.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code929.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code929.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code929.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code929.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code929.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code929.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code929.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code929.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code929.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code929.extra 4))⟩, Sum.inl 3)]

private def code930 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 2, 2].get⟩

private def adj930 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 10], [7, 9, 11], [2, 7], [5, 6], [4, 9], [5, 8], [4, 11], [5, 10]]

private def witness930 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled930 : Vector Nat 12 := #v[0, 20, 56, 36, 40, 16, 18, 14, 12, 6, 12, 6]

private def vertices930 : Vector code930.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code930.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code930.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code930.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code930.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code930.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code930.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code930.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code930.extra 4))⟩]

private def edges930 : List (code930.Vertex × code930.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code930.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code930.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code930.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code930.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code930.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code930.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code930.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code930.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code930.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code930.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code930.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code930.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code930.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code930.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code930.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code930.extra 4))⟩, Sum.inl 3)]

private def code931 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 0, 3].get⟩

private def adj931 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 8, 11], [2, 7], [6, 8], [5, 7], [4, 10], [9, 11], [5, 10]]

private def witness931 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled931 : Vector Nat 12 := #v[0, 20, 58, 36, 48, 30, 14, 8, 10, 12, 2, 6]

private def vertices931 : Vector code931.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code931.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code931.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code931.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code931.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code931.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code931.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code931.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code931.extra 4))⟩]

private def edges931 : List (code931.Vertex × code931.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code931.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code931.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code931.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code931.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code931.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code931.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code931.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code931.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code931.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code931.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code931.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code931.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code931.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code931.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code931.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code931.extra 4))⟩, Sum.inl 3)]

private def code932 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 1, 2].get⟩

private def adj932 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 10], [8, 9, 11], [2, 7], [6, 8], [5, 7], [4, 5], [4, 11], [5, 10]]

private def witness932 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled932 : Vector Nat 12 := #v[0, 20, 58, 36, 40, 16, 19, 13, 10, 12, 11, 5]

private def vertices932 : Vector code932.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code932.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code932.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code932.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code932.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code932.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code932.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code932.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code932.extra 4))⟩]

private def edges932 : List (code932.Vertex × code932.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code932.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code932.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code932.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code932.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code932.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code932.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code932.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code932.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code932.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code932.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code932.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code932.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code932.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code932.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code932.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code932.extra 4))⟩, Sum.inl 3)]

private def code933 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 0, 2].get⟩

private def adj933 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 10], [4, 9, 11], [2, 7], [6, 8], [7, 9], [5, 8], [4, 11], [5, 10]]

private def witness933 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled933 : Vector Nat 12 := #v[0, 20, 60, 36, 43, 28, 20, 12, 8, 12, 6, 3]

private def vertices933 : Vector code933.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code933.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code933.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code933.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code933.extra 4))⟩]

private def edges933 : List (code933.Vertex × code933.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code933.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code933.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code933.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code933.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code933.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code933.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code933.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code933.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code933.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code933.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code933.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code933.extra 4))⟩, Sum.inl 3)]

private def code934 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 1, 1].get⟩

private def adj934 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 11], [9, 10, 11], [2, 7], [6, 8], [7, 9], [5, 8], [4, 5], [4, 5]]

private def witness934 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 3), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 3), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (0, 1), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 3), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 3), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(7, 3), (6, 3), (4, 3), (5, 3), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled934 : Vector Nat 12 := #v[0, 60, 180, 108, 113, 59, 70, 48, 34, 36, 30, 30]

private def vertices934 : Vector code934.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code934.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code934.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code934.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code934.extra 4))⟩]

private def edges934 : List (code934.Vertex × code934.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code934.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code934.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code934.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code934.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code934.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code934.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code934.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code934.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code934.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code934.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code934.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code934.extra 4))⟩, Sum.inl 3)]

private def code935 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 5, 0, 1].get⟩

private def adj935 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 11], [4, 10, 11], [2, 7], [6, 8], [7, 9], [8, 10], [5, 9], [4, 5]]

private def witness935 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled935 : Vector Nat 12 := #v[0, 20, 61, 36, 36, 24, 26, 18, 12, 11, 16, 0]

private def vertices935 : Vector code935.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code935.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code935.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code935.extra 4))⟩]

private def edges935 : List (code935.Vertex × code935.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code935.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code935.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code935.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code935.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code935.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code935.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code935.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code935.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code935.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code935.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code935.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice924" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 924 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 924).take 12 = [[18, 288, 304, 563, 563], [18, 288, 305, 560, 565], [18, 288, 305, 561, 564], [18, 288, 305, 562, 563], [18, 288, 306, 560, 564], [18, 288, 306, 561, 563], [18, 288, 306, 562, 562], [18, 288, 307, 560, 563], [18, 288, 307, 561, 562], [18, 288, 308, 560, 562], [18, 288, 308, 561, 561], [18, 288, 309, 560, 561]] from by decide +kernel) <|
        scoresOn_cons_of_compact code924 adj924 witness924 scaled924 6 vertices924 edges924 [18, 288, 304, 563, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code925 adj925 witness925 scaled925 2 vertices925 edges925 [18, 288, 305, 560, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code926 adj926 witness926 scaled926 2 vertices926 edges926 [18, 288, 305, 561, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code927 adj927 witness927 scaled927 2 vertices927 edges927 [18, 288, 305, 562, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code928 adj928 witness928 scaled928 2 vertices928 edges928 [18, 288, 306, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code929 adj929 witness929 scaled929 6 vertices929 edges929 [18, 288, 306, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code930 adj930 witness930 scaled930 2 vertices930 edges930 [18, 288, 306, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code931 adj931 witness931 scaled931 2 vertices931 edges931 [18, 288, 307, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code932 adj932 witness932 scaled932 2 vertices932 edges932 [18, 288, 307, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code933 adj933 witness933 scaled933 2 vertices933 edges933 [18, 288, 308, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code934 adj934 witness934 scaled934 6 vertices934 edges934 [18, 288, 308, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code935 adj935 witness935 scaled935 2 vertices935 edges935 [18, 288, 309, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At924N12Extra
