/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At900N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 900 through 911. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At900N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code900 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 1, 2].get⟩

private def adj900 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 10], [8, 9, 11], [2, 6], [5, 7], [6, 8], [4, 7], [3, 4], [3, 11], [4, 10]]

private def witness900 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled900 : Vector Nat 12 := #v[0, 20, 51, 39, 23, 21, 15, 13, 15, 15, 10, 6]

private def vertices900 : Vector code900.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code900.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code900.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code900.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code900.extra 4))⟩]

private def edges900 : List (code900.Vertex × code900.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code900.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code900.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code900.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code900.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code900.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code900.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code900.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code900.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code900.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code900.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code900.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code900.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code900.extra 4))⟩, Sum.inl 3)]

private def code901 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 0, 2].get⟩

private def adj901 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 9, 11], [2, 6], [5, 7], [6, 8], [7, 9], [4, 8], [3, 11], [4, 10]]

private def witness901 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled901 : Vector Nat 12 := #v[0, 60, 159, 128, 98, 69, 47, 35, 39, 57, 17, 11]

private def vertices901 : Vector code901.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code901.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code901.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code901.extra 4))⟩]

private def edges901 : List (code901.Vertex × code901.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code901.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code901.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code901.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code901.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code901.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code901.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code901.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code901.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code901.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code901.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code901.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code901.extra 4))⟩, Sum.inl 3)]

private def code902 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 1, 1].get⟩

private def adj902 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [9, 10, 11], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [4, 8], [3, 4]]

private def witness902 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (6, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled902 : Vector Nat 12 := #v[0, 20, 52, 35, 23, 26, 20, 16, 14, 10, 16, 10]

private def vertices902 : Vector code902.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code902.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code902.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code902.extra 4))⟩]

private def edges902 : List (code902.Vertex × code902.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code902.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code902.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code902.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code902.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code902.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code902.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code902.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code902.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code902.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code902.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code902.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code902.extra 4))⟩, Sum.inl 3)]

private def code903 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 6, 0, 1].get⟩

private def adj903 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 10, 11], [2, 6], [5, 7], [6, 8], [7, 9], [8, 11], [3, 4], [4, 9]]

private def witness903 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled903 : Vector Nat 12 := #v[0, 20, 53, 35, 27, 27, 21, 16, 13, 15, 0, 21]

private def vertices903 : Vector code903.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code903.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code903.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code903.extra 2))⟩]

private def edges903 : List (code903.Vertex × code903.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code903.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code903.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code903.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code903.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code903.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code903.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code903.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code903.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code903.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code903.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code903.extra 4))⟩, Sum.inl 3)]

private def code904 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 0, 5].get⟩

private def adj904 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 6, 11], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness904 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled904 : Vector Nat 12 := #v[0, 20, 38, 37, 21, 37, 21, 21, 11, 6, 11, 21]

private def vertices904 : Vector code904.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code904.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code904.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code904.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code904.extra 4))⟩]

private def edges904 : List (code904.Vertex × code904.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code904.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code904.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code904.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code904.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code904.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code904.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code904.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code904.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code904.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code904.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code904.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code904.extra 4))⟩, Sum.inl 3)]

private def code905 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 1, 4].get⟩

private def adj905 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [6, 7, 11], [2, 5], [3, 5], [3, 9], [8, 10], [9, 11], [5, 10]]

private def witness905 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled905 : Vector Nat 12 := #v[0, 20, 42, 33, 23, 33, 23, 10, 16, 8, 8, 16]

private def vertices905 : Vector code905.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code905.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code905.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code905.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code905.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code905.extra 4))⟩]

private def edges905 : List (code905.Vertex × code905.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code905.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code905.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code905.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code905.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code905.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code905.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code905.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code905.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code905.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code905.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code905.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code905.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code905.extra 4))⟩, Sum.inl 3)]

private def code906 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 2, 3].get⟩

private def adj906 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 8, 11], [2, 5], [3, 8], [5, 7], [3, 10], [9, 11], [5, 10]]

private def witness906 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled906 : Vector Nat 12 := #v[0, 20, 44, 31, 24, 31, 24, 8, 8, 12, 8, 12]

private def vertices906 : Vector code906.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code906.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code906.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code906.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code906.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code906.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code906.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code906.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code906.extra 4))⟩]

private def edges906 : List (code906.Vertex × code906.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code906.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code906.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code906.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code906.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code906.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code906.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code906.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code906.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code906.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code906.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code906.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code906.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code906.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code906.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code906.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code906.extra 4))⟩, Sum.inl 3)]

private def code907 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 0, 4].get⟩

private def adj907 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 7, 11], [2, 7], [5, 6], [3, 9], [8, 10], [9, 11], [5, 10]]

private def witness907 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 3), (6, 3), (5, 3), (3, 2), (4, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled907 : Vector Nat 12 := #v[0, 60, 125, 130, 92, 106, 45, 52, 52, 21, 17, 44]

private def vertices907 : Vector code907.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code907.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code907.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code907.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code907.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code907.extra 4))⟩]

private def edges907 : List (code907.Vertex × code907.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code907.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code907.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code907.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code907.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code907.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code907.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code907.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code907.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code907.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code907.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code907.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code907.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code907.extra 4))⟩, Sum.inl 3)]

private def code908 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 1, 3].get⟩

private def adj908 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [7, 8, 11], [2, 7], [5, 6], [3, 5], [3, 10], [9, 11], [5, 10]]

private def witness908 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled908 : Vector Nat 12 := #v[0, 20, 44, 35, 28, 27, 20, 20, 10, 13, 6, 9]

private def vertices908 : Vector code908.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code908.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code908.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code908.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code908.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code908.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code908.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code908.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code908.extra 4))⟩]

private def edges908 : List (code908.Vertex × code908.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code908.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code908.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code908.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code908.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code908.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code908.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code908.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code908.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code908.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code908.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code908.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code908.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code908.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code908.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code908.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code908.extra 4))⟩, Sum.inl 3)]

private def code909 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 2, 2].get⟩

private def adj909 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 10], [2, 3], [7, 9, 11], [2, 7], [5, 6], [3, 9], [5, 8], [3, 11], [5, 10]]

private def witness909 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 3), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (4, 3), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 3), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled909 : Vector Nat 12 := #v[0, 60, 136, 100, 86, 76, 64, 62, 31, 25, 31, 25]

private def vertices909 : Vector code909.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code909.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code909.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code909.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code909.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code909.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code909.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code909.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code909.extra 4))⟩]

private def edges909 : List (code909.Vertex × code909.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code909.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code909.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code909.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code909.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code909.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code909.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code909.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code909.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code909.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code909.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code909.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code909.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code909.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code909.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code909.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code909.extra 4))⟩, Sum.inl 3)]

private def code910 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 0, 3].get⟩

private def adj910 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 8, 11], [2, 7], [6, 8], [5, 7], [3, 10], [9, 11], [5, 10]]

private def witness910 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled910 : Vector Nat 12 := #v[0, 20, 45, 43, 35, 31, 14, 13, 15, 11, 2, 7]

private def vertices910 : Vector code910.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code910.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code910.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code910.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code910.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code910.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code910.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code910.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code910.extra 4))⟩]

private def edges910 : List (code910.Vertex × code910.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code910.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code910.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code910.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code910.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code910.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code910.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code910.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code910.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code910.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code910.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code910.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code910.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code910.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code910.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code910.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code910.extra 4))⟩, Sum.inl 3)]

private def code911 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 1, 2].get⟩

private def adj911 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 10], [2, 3], [8, 9, 11], [2, 7], [6, 8], [5, 7], [3, 5], [3, 11], [5, 10]]

private def witness911 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled911 : Vector Nat 12 := #v[0, 20, 47, 35, 33, 21, 19, 17, 17, 11, 10, 6]

private def vertices911 : Vector code911.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code911.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code911.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code911.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code911.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code911.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code911.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code911.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code911.extra 4))⟩]

private def edges911 : List (code911.Vertex × code911.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code911.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code911.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code911.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code911.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code911.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code911.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code911.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code911.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code911.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code911.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code911.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code911.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code911.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code911.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code911.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code911.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice900" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 900 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 900).take 12 = [[17, 288, 308, 561, 562], [17, 288, 309, 560, 562], [17, 288, 309, 561, 561], [17, 288, 310, 560, 561], [17, 289, 305, 560, 565], [17, 289, 305, 561, 564], [17, 289, 305, 562, 563], [17, 289, 306, 560, 564], [17, 289, 306, 561, 563], [17, 289, 306, 562, 562], [17, 289, 307, 560, 563], [17, 289, 307, 561, 562]] from by decide +kernel) <|
        scoresOn_cons_of_compact code900 adj900 witness900 scaled900 2 vertices900 edges900 [17, 288, 308, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code901 adj901 witness901 scaled901 6 vertices901 edges901 [17, 288, 309, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code902 adj902 witness902 scaled902 2 vertices902 edges902 [17, 288, 309, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code903 adj903 witness903 scaled903 2 vertices903 edges903 [17, 288, 310, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code904 adj904 witness904 scaled904 2 vertices904 edges904 [17, 289, 305, 560, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code905 adj905 witness905 scaled905 2 vertices905 edges905 [17, 289, 305, 561, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code906 adj906 witness906 scaled906 2 vertices906 edges906 [17, 289, 305, 562, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code907 adj907 witness907 scaled907 6 vertices907 edges907 [17, 289, 306, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code908 adj908 witness908 scaled908 2 vertices908 edges908 [17, 289, 306, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code909 adj909 witness909 scaled909 6 vertices909 edges909 [17, 289, 306, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code910 adj910 witness910 scaled910 2 vertices910 edges910 [17, 289, 307, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code911 adj911 witness911 scaled911 2 vertices911 edges911 [17, 289, 307, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At900N12Extra
