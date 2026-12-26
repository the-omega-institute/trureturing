/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At672N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 672 through 683. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At672N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code672 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 1, 5].get⟩

private def adj672 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 4, 5], [1, 4, 9], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8]]

private def witness672 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (3, 1), (2, 1), (4, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled672 : Vector Nat 10 := #v[0, 63, 65, 65, 15, 45, 31, 24, 31, 45]

private def vertices672 : Vector code672.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code672.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code672.extra 4))⟩]

private def edges672 : List (code672.Vertex × code672.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code672.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code672.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code672.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code672.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code672.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code672.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code672.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code672.extra 4))⟩, Sum.inl 3)]

private def code673 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 2, 4].get⟩

private def adj673 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 5, 9], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [3, 8]]

private def witness673 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled673 : Vector Nat 10 := #v[0, 22, 22, 22, 5, 5, 12, 7, 7, 12]

private def vertices673 : Vector code673.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code673.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code673.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code673.extra 4))⟩]

private def edges673 : List (code673.Vertex × code673.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code673.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code673.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code673.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code673.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code673.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code673.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code673.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code673.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code673.extra 4))⟩, Sum.inl 3)]

private def code674 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 3, 3].get⟩

private def adj674 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 6, 9], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [3, 8]]

private def witness674 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled674 : Vector Nat 10 := #v[0, 70, 71, 71, 26, 16, 26, 26, 16, 26]

private def vertices674 : Vector code674.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code674.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code674.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code674.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code674.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code674.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code674.extra 4))⟩]

private def edges674 : List (code674.Vertex × code674.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code674.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code674.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code674.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code674.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code674.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code674.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code674.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code674.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code674.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code674.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code674.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code674.extra 4))⟩, Sum.inl 3)]

private def code675 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 0, 5].get⟩

private def adj675 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 4, 9], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8]]

private def witness675 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled675 : Vector Nat 10 := #v[0, 19, 28, 23, 6, 16, 10, 6, 8, 14]

private def vertices675 : Vector code675.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code675.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code675.extra 4))⟩]

private def edges675 : List (code675.Vertex × code675.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code675.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code675.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code675.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code675.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code675.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code675.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code675.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code675.extra 4))⟩, Sum.inl 3)]

private def code676 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 1, 4].get⟩

private def adj676 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 5, 6], [4, 5, 9], [1, 3], [2, 3], [2, 7], [6, 8], [7, 9], [3, 8]]

private def witness676 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled676 : Vector Nat 10 := #v[0, 21, 23, 19, 10, 6, 13, 8, 7, 11]

private def vertices676 : Vector code676.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code676.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code676.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code676.extra 4))⟩]

private def edges676 : List (code676.Vertex × code676.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code676.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code676.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code676.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code676.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code676.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code676.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code676.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code676.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code676.extra 4))⟩, Sum.inl 3)]

private def code677 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 2, 3].get⟩

private def adj677 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 6, 9], [1, 3], [2, 6], [3, 5], [2, 8], [7, 9], [3, 8]]

private def witness677 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled677 : Vector Nat 10 := #v[0, 22, 23, 19, 11, 7, 6, 10, 6, 8]

private def vertices677 : Vector code677.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code677.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code677.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code677.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code677.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code677.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code677.extra 4))⟩]

private def edges677 : List (code677.Vertex × code677.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code677.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code677.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code677.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code677.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code677.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code677.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code677.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code677.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code677.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code677.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code677.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code677.extra 4))⟩, Sum.inl 3)]

private def code678 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 0, 4].get⟩

private def adj678 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 5, 9], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [3, 8]]

private def witness678 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled678 : Vector Nat 10 := #v[0, 22, 31, 24, 4, 6, 13, 6, 5, 11]

private def vertices678 : Vector code678.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code678.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code678.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code678.extra 4))⟩]

private def edges678 : List (code678.Vertex × code678.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code678.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code678.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code678.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code678.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code678.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code678.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code678.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code678.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code678.extra 4))⟩, Sum.inl 3)]

private def code679 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 1, 3].get⟩

private def adj679 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 6, 7], [5, 6, 9], [1, 5], [3, 4], [2, 3], [2, 8], [7, 9], [3, 8]]

private def witness679 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 3), (4, 3), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled679 : Vector Nat 10 := #v[0, 71, 78, 57, 27, 28, 27, 31, 18, 23]

private def vertices679 : Vector code679.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code679.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code679.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code679.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code679.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code679.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code679.extra 4))⟩]

private def edges679 : List (code679.Vertex × code679.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code679.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code679.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code679.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code679.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code679.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code679.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code679.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code679.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code679.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code679.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code679.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code679.extra 4))⟩, Sum.inl 3)]

private def code680 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 2, 2].get⟩

private def adj680 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 7, 9], [1, 5], [3, 4], [2, 7], [3, 6], [2, 9], [3, 8]]

private def witness680 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled680 : Vector Nat 10 := #v[0, 24, 24, 16, 10, 10, 8, 6, 8, 6]

private def vertices680 : Vector code680.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code680.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code680.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code680.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code680.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code680.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code680.extra 4))⟩]

private def edges680 : List (code680.Vertex × code680.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code680.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code680.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code680.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code680.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code680.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code680.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code680.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code680.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code680.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code680.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code680.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code680.extra 4))⟩, Sum.inl 3)]

private def code681 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 0, 3].get⟩

private def adj681 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 6, 9], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [3, 8]]

private def witness681 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled681 : Vector Nat 10 := #v[0, 26, 30, 24, 8, 6, 10, 8, 2, 6]

private def vertices681 : Vector code681.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code681.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code681.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code681.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code681.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code681.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code681.extra 4))⟩]

private def edges681 : List (code681.Vertex × code681.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code681.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code681.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code681.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code681.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code681.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code681.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code681.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code681.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code681.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code681.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code681.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code681.extra 4))⟩, Sum.inl 3)]

private def code682 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 1, 2].get⟩

private def adj682 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 7, 8], [6, 7, 9], [1, 5], [4, 6], [3, 5], [2, 3], [2, 9], [3, 8]]

private def witness682 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled682 : Vector Nat 10 := #v[0, 26, 24, 16, 11, 9, 10, 8, 7, 5]

private def vertices682 : Vector code682.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code682.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code682.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code682.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code682.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code682.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code682.extra 4))⟩]

private def edges682 : List (code682.Vertex × code682.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code682.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code682.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code682.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code682.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code682.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code682.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code682.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code682.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code682.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code682.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code682.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code682.extra 4))⟩, Sum.inl 3)]

private def code683 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 0, 2].get⟩

private def adj683 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 7, 9], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [3, 8]]

private def witness683 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled683 : Vector Nat 10 := #v[0, 28, 27, 22, 12, 8, 8, 12, 4, 3]

private def vertices683 : Vector code683.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code683.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code683.extra 4))⟩]

private def edges683 : List (code683.Vertex × code683.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code683.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code683.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code683.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code683.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code683.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code683.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code683.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code683.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code683.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice672" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 672 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 672).take 12 = [[16, 288, 304, 561, 565], [16, 288, 304, 562, 564], [16, 288, 304, 563, 563], [16, 288, 305, 560, 565], [16, 288, 305, 561, 564], [16, 288, 305, 562, 563], [16, 288, 306, 560, 564], [16, 288, 306, 561, 563], [16, 288, 306, 562, 562], [16, 288, 307, 560, 563], [16, 288, 307, 561, 562], [16, 288, 308, 560, 562]] from by decide +kernel) <|
        scoresOn_cons_of_compact code672 adj672 witness672 scaled672 6 vertices672 edges672 [16, 288, 304, 561, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code673 adj673 witness673 scaled673 2 vertices673 edges673 [16, 288, 304, 562, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code674 adj674 witness674 scaled674 6 vertices674 edges674 [16, 288, 304, 563, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code675 adj675 witness675 scaled675 2 vertices675 edges675 [16, 288, 305, 560, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code676 adj676 witness676 scaled676 2 vertices676 edges676 [16, 288, 305, 561, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code677 adj677 witness677 scaled677 2 vertices677 edges677 [16, 288, 305, 562, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code678 adj678 witness678 scaled678 2 vertices678 edges678 [16, 288, 306, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code679 adj679 witness679 scaled679 6 vertices679 edges679 [16, 288, 306, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code680 adj680 witness680 scaled680 2 vertices680 edges680 [16, 288, 306, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code681 adj681 witness681 scaled681 2 vertices681 edges681 [16, 288, 307, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code682 adj682 witness682 scaled682 2 vertices682 edges682 [16, 288, 307, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code683 adj683 witness683 scaled683 2 vertices683 edges683 [16, 288, 308, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At672N12
