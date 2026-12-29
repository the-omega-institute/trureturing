/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At888N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 888 through 899. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At888N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code888 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 3, 4].get⟩

private def adj888 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 7, 11], [3, 6], [5, 7], [4, 6], [3, 9], [8, 10], [9, 11], [4, 10]]

private def witness888 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled888 : Vector Nat 12 := #v[0, 20, 46, 37, 37, 11, 6, 11, 16, 8, 8, 16]

private def vertices888 : Vector code888.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code888.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code888.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code888.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code888.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code888.extra 4))⟩]

private def edges888 : List (code888.Vertex × code888.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code888.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code888.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code888.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code888.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code888.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code888.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code888.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code888.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code888.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code888.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code888.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code888.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code888.extra 4))⟩, Sum.inl 3)]

private def code889 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 0, 6].get⟩

private def adj889 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 5, 11], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness889 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 2), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 3), (6, 3), (5, 3), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled889 : Vector Nat 12 := #v[0, 60, 119, 136, 106, 33, 79, 55, 33, 29, 47, 71]

private def vertices889 : Vector code889.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code889.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code889.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code889.extra 4))⟩]

private def edges889 : List (code889.Vertex × code889.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code889.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code889.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code889.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code889.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code889.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code889.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code889.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code889.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code889.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code889.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code889.extra 4))⟩, Sum.inl 3)]

private def code890 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 1, 5].get⟩

private def adj890 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [5, 6, 11], [2, 4], [3, 4], [3, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness890 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled890 : Vector Nat 12 := #v[0, 20, 42, 37, 29, 18, 9, 23, 15, 9, 11, 19]

private def vertices890 : Vector code890.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code890.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code890.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code890.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code890.extra 4))⟩]

private def edges890 : List (code890.Vertex × code890.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code890.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code890.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code890.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code890.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code890.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code890.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code890.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code890.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code890.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code890.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code890.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code890.extra 4))⟩, Sum.inl 3)]

private def code891 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 2, 4].get⟩

private def adj891 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 7, 11], [2, 4], [3, 7], [4, 6], [3, 9], [8, 10], [9, 11], [4, 10]]

private def witness891 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 3), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled891 : Vector Nat 12 := #v[0, 60, 133, 112, 88, 61, 31, 25, 56, 34, 28, 44]

private def vertices891 : Vector code891.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code891.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code891.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code891.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code891.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code891.extra 4))⟩]

private def edges891 : List (code891.Vertex × code891.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code891.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code891.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code891.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code891.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code891.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code891.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code891.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code891.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code891.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code891.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code891.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code891.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code891.extra 4))⟩, Sum.inl 3)]

private def code892 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 3, 3].get⟩

private def adj892 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 9], [5, 8, 11], [2, 4], [3, 7], [6, 8], [4, 7], [3, 10], [9, 11], [4, 10]]

private def witness892 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled892 : Vector Nat 12 := #v[0, 20, 44, 37, 29, 20, 14, 8, 10, 14, 8, 10]

private def vertices892 : Vector code892.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code892.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code892.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code892.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code892.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code892.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code892.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code892.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code892.extra 4))⟩]

private def edges892 : List (code892.Vertex × code892.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code892.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code892.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code892.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code892.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code892.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code892.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code892.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code892.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code892.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code892.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code892.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code892.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code892.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code892.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code892.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code892.extra 4))⟩, Sum.inl 3)]

private def code893 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 0, 5].get⟩

private def adj893 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 6, 11], [2, 6], [4, 5], [3, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness893 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled893 : Vector Nat 12 := #v[0, 20, 43, 51, 35, 6, 7, 23, 13, 6, 9, 19]

private def vertices893 : Vector code893.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code893.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code893.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code893.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code893.extra 4))⟩]

private def edges893 : List (code893.Vertex × code893.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code893.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code893.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code893.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code893.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code893.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code893.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code893.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code893.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code893.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code893.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code893.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code893.extra 4))⟩, Sum.inl 3)]

private def code894 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 1, 4].get⟩

private def adj894 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [6, 7, 11], [2, 6], [4, 5], [3, 4], [3, 9], [8, 10], [9, 11], [4, 10]]

private def witness894 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled894 : Vector Nat 12 := #v[0, 20, 45, 43, 27, 14, 13, 14, 20, 12, 8, 12]

private def vertices894 : Vector code894.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code894.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code894.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code894.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code894.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code894.extra 4))⟩]

private def edges894 : List (code894.Vertex × code894.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code894.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code894.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code894.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code894.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code894.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code894.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code894.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code894.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code894.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code894.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code894.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code894.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code894.extra 4))⟩, Sum.inl 3)]

private def code895 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 2, 3].get⟩

private def adj895 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 8, 11], [2, 6], [4, 5], [3, 8], [4, 7], [3, 10], [9, 11], [4, 10]]

private def witness895 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled895 : Vector Nat 12 := #v[0, 20, 46, 39, 23, 18, 16, 12, 8, 16, 10, 10]

private def vertices895 : Vector code895.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code895.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code895.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code895.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code895.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code895.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code895.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code895.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code895.extra 4))⟩]

private def edges895 : List (code895.Vertex × code895.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code895.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code895.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code895.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code895.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code895.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code895.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code895.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code895.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code895.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code895.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code895.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code895.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code895.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code895.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code895.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code895.extra 4))⟩, Sum.inl 3)]

private def code896 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 0, 4].get⟩

private def adj896 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 7, 11], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [9, 11], [4, 10]]

private def witness896 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled896 : Vector Nat 12 := #v[0, 60, 144, 152, 110, 35, 23, 36, 54, 23, 17, 42]

private def vertices896 : Vector code896.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code896.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code896.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code896.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code896.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code896.extra 4))⟩]

private def edges896 : List (code896.Vertex × code896.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code896.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code896.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code896.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code896.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code896.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code896.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code896.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code896.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code896.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code896.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code896.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code896.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code896.extra 4))⟩, Sum.inl 3)]

private def code897 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 1, 3].get⟩

private def adj897 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [7, 8, 11], [2, 6], [5, 7], [4, 6], [3, 4], [3, 10], [9, 11], [4, 10]]

private def witness897 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled897 : Vector Nat 12 := #v[0, 20, 48, 43, 25, 16, 12, 12, 16, 15, 8, 9]

private def vertices897 : Vector code897.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code897.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code897.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code897.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code897.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code897.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code897.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code897.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code897.extra 4))⟩]

private def edges897 : List (code897.Vertex × code897.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code897.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code897.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code897.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code897.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code897.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code897.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code897.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code897.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code897.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code897.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code897.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code897.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code897.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code897.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code897.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code897.extra 4))⟩, Sum.inl 3)]

private def code898 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 2, 2].get⟩

private def adj898 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 10], [7, 9, 11], [2, 6], [5, 7], [4, 6], [3, 9], [4, 8], [3, 11], [4, 10]]

private def witness898 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 3), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 3), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(6, 3), (5, 3), (4, 3), (3, 2), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled898 : Vector Nat 12 := #v[0, 60, 146, 120, 64, 56, 44, 42, 41, 29, 41, 29]

private def vertices898 : Vector code898.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code898.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code898.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code898.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code898.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code898.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code898.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code898.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code898.extra 4))⟩]

private def edges898 : List (code898.Vertex × code898.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code898.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code898.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code898.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code898.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code898.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code898.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code898.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code898.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code898.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code898.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code898.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code898.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code898.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code898.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code898.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code898.extra 4))⟩, Sum.inl 3)]

private def code899 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 0, 3].get⟩

private def adj899 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 8, 11], [2, 6], [5, 7], [6, 8], [4, 7], [3, 10], [9, 11], [4, 10]]

private def witness899 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled899 : Vector Nat 12 := #v[0, 20, 51, 47, 35, 17, 10, 9, 15, 11, 2, 7]

private def vertices899 : Vector code899.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code899.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code899.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code899.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code899.extra 4))⟩]

private def edges899 : List (code899.Vertex × code899.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code899.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code899.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code899.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code899.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code899.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code899.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code899.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code899.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code899.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code899.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code899.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code899.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code899.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice888" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 888 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 888).take 12 = [[17, 288, 304, 563, 564], [17, 288, 305, 560, 566], [17, 288, 305, 561, 565], [17, 288, 305, 562, 564], [17, 288, 305, 563, 563], [17, 288, 306, 560, 565], [17, 288, 306, 561, 564], [17, 288, 306, 562, 563], [17, 288, 307, 560, 564], [17, 288, 307, 561, 563], [17, 288, 307, 562, 562], [17, 288, 308, 560, 563]] from by decide +kernel) <|
        scoresOn_cons_of_compact code888 adj888 witness888 scaled888 2 vertices888 edges888 [17, 288, 304, 563, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code889 adj889 witness889 scaled889 6 vertices889 edges889 [17, 288, 305, 560, 566]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code890 adj890 witness890 scaled890 2 vertices890 edges890 [17, 288, 305, 561, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code891 adj891 witness891 scaled891 6 vertices891 edges891 [17, 288, 305, 562, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code892 adj892 witness892 scaled892 2 vertices892 edges892 [17, 288, 305, 563, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code893 adj893 witness893 scaled893 2 vertices893 edges893 [17, 288, 306, 560, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code894 adj894 witness894 scaled894 2 vertices894 edges894 [17, 288, 306, 561, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code895 adj895 witness895 scaled895 2 vertices895 edges895 [17, 288, 306, 562, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code896 adj896 witness896 scaled896 6 vertices896 edges896 [17, 288, 307, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code897 adj897 witness897 scaled897 2 vertices897 edges897 [17, 288, 307, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code898 adj898 witness898 scaled898 6 vertices898 edges898 [17, 288, 307, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code899 adj899 witness899 scaled899 2 vertices899 edges899 [17, 288, 308, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At888N12Extra
