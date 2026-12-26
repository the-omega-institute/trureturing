/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At720N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 720 through 731. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At720N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code720 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 1, 1].get⟩

private def adj720 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [7, 8, 9], [2, 7], [5, 6], [4, 5], [4, 5]]

private def witness720 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 3), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 3), (1, 1), (1, 1)], #v[(6, 3), (5, 3), (3, 3), (4, 3), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 3), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2), (0, 1)]]

private def scaled720 : Vector Nat 10 := #v[0, 48, 122, 84, 73, 25, 34, 20, 13, 13]

private def vertices720 : Vector code720.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code720.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code720.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code720.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code720.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code720.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code720.extra 4))⟩]

private def edges720 : List (code720.Vertex × code720.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code720.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code720.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code720.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code720.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code720.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code720.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code720.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code720.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code720.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code720.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code720.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code720.extra 4))⟩, Sum.inl 3)]

private def code721 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 0, 1].get⟩

private def adj721 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 8, 9], [2, 7], [6, 8], [5, 7], [4, 5]]

private def witness721 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled721 : Vector Nat 10 := #v[0, 16, 42, 28, 23, 11, 13, 7, 6, 0]

private def vertices721 : Vector code721.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code721.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code721.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code721.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code721.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code721.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code721.extra 4))⟩]

private def edges721 : List (code721.Vertex × code721.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code721.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code721.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code721.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code721.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code721.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code721.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code721.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code721.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code721.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code721.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code721.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code721.extra 4))⟩, Sum.inl 3)]

private def code722 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 0, 2].get⟩

private def adj722 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 7, 9], [2, 6], [4, 9], [6, 8]]

private def witness722 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled722 : Vector Nat 10 := #v[0, 16, 38, 28, 16, 16, 16, 16, 2, 2]

private def vertices722 : Vector code722.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code722.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code722.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code722.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code722.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code722.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code722.extra 4))⟩]

private def edges722 : List (code722.Vertex × code722.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code722.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code722.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code722.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code722.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code722.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code722.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code722.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code722.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code722.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code722.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code722.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code722.extra 4))⟩, Sum.inl 3)]

private def code723 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 1, 1].get⟩

private def adj723 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [7, 8, 9], [2, 6], [4, 6], [4, 6]]

private def witness723 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2), (3, 3), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 3), (2, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 2), (3, 3), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 3), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled723 : Vector Nat 10 := #v[0, 48, 118, 84, 43, 50, 43, 50, 7, 7]

private def vertices723 : Vector code723.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code723.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code723.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code723.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code723.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code723.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code723.extra 4))⟩]

private def edges723 : List (code723.Vertex × code723.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code723.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code723.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code723.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code723.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code723.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code723.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code723.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code723.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code723.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code723.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code723.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code723.extra 4))⟩, Sum.inl 3)]

private def code724 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 0, 1].get⟩

private def adj724 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 8, 9], [2, 8], [6, 7], [4, 6]]

private def witness724 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled724 : Vector Nat 10 := #v[0, 16, 40, 28, 17, 21, 8, 13, 9, 0]

private def vertices724 : Vector code724.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code724.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code724.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code724.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code724.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code724.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code724.extra 4))⟩]

private def edges724 : List (code724.Vertex × code724.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code724.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code724.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code724.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code724.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code724.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code724.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code724.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code724.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code724.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code724.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code724.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code724.extra 4))⟩, Sum.inl 3)]

private def code725 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 0, 3].get⟩

private def adj725 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 5, 7], [2, 4, 9], [2, 3], [4, 8], [7, 9], [5, 8]]

private def witness725 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled725 : Vector Nat 10 := #v[0, 16, 40, 28, 17, 17, 36, 7, 2, 7]

private def vertices725 : Vector code725.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code725.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code725.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code725.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code725.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code725.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code725.extra 4))⟩]

private def edges725 : List (code725.Vertex × code725.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code725.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code725.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code725.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code725.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code725.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code725.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code725.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code725.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code725.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code725.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code725.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code725.extra 4))⟩, Sum.inl 3)]

private def code726 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 1, 2].get⟩

private def adj726 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 8], [2, 7, 9], [2, 3], [4, 5], [4, 9], [5, 8]]

private def witness726 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled726 : Vector Nat 10 := #v[0, 16, 41, 28, 17, 17, 36, 1, 2, 2]

private def vertices726 : Vector code726.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code726.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code726.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code726.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code726.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code726.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code726.extra 4))⟩]

private def edges726 : List (code726.Vertex × code726.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code726.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code726.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code726.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code726.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code726.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code726.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code726.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code726.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code726.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code726.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code726.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code726.extra 4))⟩, Sum.inl 3)]

private def code727 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 0, 2].get⟩

private def adj727 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 7, 9], [2, 3], [2, 5], [4, 9], [5, 8]]

private def witness727 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (3, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 3)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (0, 1), (3, 3), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 2), (3, 1), (3, 3), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (3, 3), (5, 3), (2, 2), (1, 1), (4, 3), (2, 1), (1, 1), (0, 1)]]

private def scaled727 : Vector Nat 10 := #v[0, 48, 125, 84, 72, 36, 108, 25, 13, 5]

private def vertices727 : Vector code727.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code727.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code727.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code727.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code727.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code727.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code727.extra 4))⟩]

private def edges727 : List (code727.Vertex × code727.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code727.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code727.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code727.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code727.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code727.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code727.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code727.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code727.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code727.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code727.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code727.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code727.extra 4))⟩, Sum.inl 3)]

private def code728 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 1, 1].get⟩

private def adj728 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [7, 8, 9], [2, 3], [2, 5], [4, 5], [4, 5]]

private def witness728 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (0, 1), (3, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled728 : Vector Nat 10 := #v[0, 16, 42, 28, 21, 5, 36, 10, 1, 1]

private def vertices728 : Vector code728.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code728.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code728.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code728.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code728.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code728.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code728.extra 4))⟩]

private def edges728 : List (code728.Vertex × code728.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code728.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code728.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code728.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code728.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code728.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code728.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code728.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code728.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code728.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code728.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code728.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code728.extra 4))⟩, Sum.inl 3)]

private def code729 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 0, 1].get⟩

private def adj729 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 8, 9], [2, 3], [2, 8], [5, 7], [4, 5]]

private def witness729 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled729 : Vector Nat 10 := #v[0, 16, 43, 28, 21, 5, 36, 10, 3, 0]

private def vertices729 : Vector code729.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code729.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code729.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code729.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code729.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code729.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code729.extra 4))⟩]

private def edges729 : List (code729.Vertex × code729.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code729.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code729.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code729.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code729.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code729.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code729.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code729.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code729.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code729.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code729.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code729.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code729.extra 4))⟩, Sum.inl 3)]

private def code730 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 0, 1].get⟩

private def adj730 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 8, 9], [2, 3], [2, 6], [4, 6]]

private def witness730 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1)]]

private def scaled730 : Vector Nat 10 := #v[0, 16, 42, 28, 9, 15, 9, 36, 15, 0]

private def vertices730 : Vector code730.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code730.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code730.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code730.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code730.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code730.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code730.extra 4))⟩]

private def edges730 : List (code730.Vertex × code730.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code730.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code730.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code730.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code730.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code730.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code730.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code730.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code730.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code730.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code730.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code730.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code730.extra 4))⟩, Sum.inl 3)]

private def code731 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 0, 2].get⟩

private def adj731 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 5, 8], [2, 4, 9], [3, 7], [2, 6], [4, 9], [5, 8]]

private def witness731 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 2), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled731 : Vector Nat 10 := #v[0, 16, 40, 28, 13, 13, 36, 40, 1, 1]

private def vertices731 : Vector code731.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code731.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code731.extra 4))⟩]

private def edges731 : List (code731.Vertex × code731.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code731.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code731.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code731.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code731.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code731.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code731.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code731.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code731.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code731.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice720" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 720 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 720).take 12 = [[18, 288, 306, 561, 561], [18, 288, 307, 560, 561], [18, 289, 305, 560, 562], [18, 289, 305, 561, 561], [18, 289, 306, 560, 561], [19, 288, 304, 560, 563], [19, 288, 304, 561, 562], [19, 288, 305, 560, 562], [19, 288, 305, 561, 561], [19, 288, 306, 560, 561], [19, 289, 305, 560, 561], [20, 288, 304, 560, 562]] from by decide +kernel) <|
        scoresOn_cons_of_compact code720 adj720 witness720 scaled720 6 vertices720 edges720 [18, 288, 306, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code721 adj721 witness721 scaled721 2 vertices721 edges721 [18, 288, 307, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code722 adj722 witness722 scaled722 2 vertices722 edges722 [18, 289, 305, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code723 adj723 witness723 scaled723 6 vertices723 edges723 [18, 289, 305, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code724 adj724 witness724 scaled724 2 vertices724 edges724 [18, 289, 306, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code725 adj725 witness725 scaled725 2 vertices725 edges725 [19, 288, 304, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code726 adj726 witness726 scaled726 2 vertices726 edges726 [19, 288, 304, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code727 adj727 witness727 scaled727 6 vertices727 edges727 [19, 288, 305, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code728 adj728 witness728 scaled728 2 vertices728 edges728 [19, 288, 305, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code729 adj729 witness729 scaled729 2 vertices729 edges729 [19, 288, 306, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code730 adj730 witness730 scaled730 2 vertices730 edges730 [19, 289, 305, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code731 adj731 witness731 scaled731 2 vertices731 edges731 [20, 288, 304, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At720N12Extra
