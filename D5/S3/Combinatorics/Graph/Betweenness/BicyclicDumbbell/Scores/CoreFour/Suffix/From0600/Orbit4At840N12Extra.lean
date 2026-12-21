/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At840N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 840 through 851. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At840N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code840 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 0, 7].get⟩

private def adj840 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 4, 11], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness840 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled840 : Vector Nat 12 := #v[0, 24, 42, 36, 8, 28, 22, 16, 12, 14, 20, 26]

private def vertices840 : Vector code840.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code840.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code840.extra 4))⟩]

private def edges840 : List (code840.Vertex × code840.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code840.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code840.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inl 3)]

private def code841 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 1, 6].get⟩

private def adj841 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 6], [4, 5, 11], [1, 3], [2, 3], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness841 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled841 : Vector Nat 12 := #v[0, 27, 35, 31, 14, 12, 25, 19, 14, 13, 17, 23]

private def vertices841 : Vector code841.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code841.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code841.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code841.extra 4))⟩]

private def edges841 : List (code841.Vertex × code841.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code841.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code841.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code841.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code841.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code841.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code841.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code841.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code841.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code841.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code841.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inl 3)]

private def code842 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 2, 5].get⟩

private def adj842 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 6, 11], [1, 3], [2, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness842 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled842 : Vector Nat 12 := #v[0, 30, 35, 31, 17, 11, 10, 22, 16, 12, 14, 20]

private def vertices842 : Vector code842.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code842.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code842.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code842.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code842.extra 4))⟩]

private def edges842 : List (code842.Vertex × code842.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code842.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code842.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code842.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code842.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code842.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code842.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code842.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code842.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code842.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code842.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code842.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inl 3)]

private def code843 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 3, 4].get⟩

private def adj843 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 7, 11], [1, 3], [2, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [3, 10]]

private def witness843 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled843 : Vector Nat 12 := #v[0, 31, 36, 32, 18, 14, 10, 12, 18, 12, 11, 16]

private def vertices843 : Vector code843.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code843.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code843.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code843.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code843.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code843.extra 4))⟩]

private def edges843 : List (code843.Vertex × code843.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code843.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code843.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code843.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code843.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code843.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code843.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code843.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code843.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code843.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code843.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code843.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code843.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inl 3)]

private def code844 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 0, 6].get⟩

private def adj844 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 5, 11], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness844 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled844 : Vector Nat 12 := #v[0, 28, 48, 39, 4, 8, 26, 18, 11, 10, 16, 24]

private def vertices844 : Vector code844.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code844.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code844.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code844.extra 4))⟩]

private def edges844 : List (code844.Vertex × code844.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code844.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code844.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code844.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code844.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code844.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code844.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code844.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code844.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code844.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code844.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inl 3)]

private def code845 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 1, 5].get⟩

private def adj845 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 7], [5, 6, 11], [1, 5], [3, 4], [2, 3], [2, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness845 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 3), (5, 3), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled845 : Vector Nat 12 := #v[0, 92, 123, 99, 36, 40, 51, 68, 46, 33, 38, 58]

private def vertices845 : Vector code845.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code845.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code845.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code845.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code845.extra 4))⟩]

private def edges845 : List (code845.Vertex × code845.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code845.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code845.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code845.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code845.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code845.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code845.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code845.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code845.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code845.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code845.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code845.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inl 3)]

private def code846 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 2, 4].get⟩

private def adj846 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 7, 11], [1, 5], [3, 4], [2, 7], [3, 6], [2, 9], [8, 10], [9, 11], [3, 10]]

private def witness846 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled846 : Vector Nat 12 := #v[0, 32, 37, 29, 16, 16, 13, 11, 19, 13, 11, 15]

private def vertices846 : Vector code846.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code846.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code846.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code846.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code846.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code846.extra 4))⟩]

private def edges846 : List (code846.Vertex × code846.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code846.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code846.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code846.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code846.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code846.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code846.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code846.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code846.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code846.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code846.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code846.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code846.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inl 3)]

private def code847 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 3, 3].get⟩

private def adj847 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 9], [5, 8, 11], [1, 5], [3, 4], [2, 7], [6, 8], [3, 7], [2, 10], [9, 11], [3, 10]]

private def witness847 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 3), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 3), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled847 : Vector Nat 12 := #v[0, 98, 111, 87, 50, 50, 47, 35, 38, 47, 35, 38]

private def vertices847 : Vector code847.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code847.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code847.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code847.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code847.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code847.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code847.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code847.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code847.extra 4))⟩]

private def edges847 : List (code847.Vertex × code847.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code847.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code847.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code847.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code847.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code847.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code847.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code847.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code847.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code847.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code847.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code847.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code847.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code847.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code847.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code847.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code847.extra 4))⟩, Sum.inl 3)]

private def code848 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 0, 5].get⟩

private def adj848 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 6, 11], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness848 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled848 : Vector Nat 12 := #v[0, 34, 49, 41, 9, 7, 14, 22, 12, 6, 10, 20]

private def vertices848 : Vector code848.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code848.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code848.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code848.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code848.extra 4))⟩]

private def edges848 : List (code848.Vertex × code848.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code848.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code848.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code848.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code848.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code848.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code848.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code848.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code848.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code848.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code848.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code848.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inl 3)]

private def code849 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 1, 4].get⟩

private def adj849 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 7, 8], [6, 7, 11], [1, 5], [4, 6], [3, 5], [2, 3], [2, 9], [8, 10], [9, 11], [3, 10]]

private def witness849 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled849 : Vector Nat 12 := #v[0, 34, 42, 32, 13, 11, 14, 18, 18, 11, 9, 14]

private def vertices849 : Vector code849.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code849.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code849.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code849.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code849.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code849.extra 4))⟩]

private def edges849 : List (code849.Vertex × code849.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code849.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code849.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code849.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code849.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code849.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code849.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code849.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code849.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code849.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code849.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code849.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code849.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inl 3)]

private def code850 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 2, 3].get⟩

private def adj850 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 8, 11], [1, 5], [4, 6], [3, 5], [2, 8], [3, 7], [2, 10], [9, 11], [3, 10]]

private def witness850 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled850 : Vector Nat 12 := #v[0, 35, 38, 27, 16, 14, 16, 14, 12, 16, 12, 12]

private def vertices850 : Vector code850.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code850.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code850.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code850.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code850.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code850.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code850.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code850.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code850.extra 4))⟩]

private def edges850 : List (code850.Vertex × code850.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code850.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code850.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code850.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code850.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code850.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code850.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code850.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code850.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code850.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code850.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code850.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code850.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code850.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code850.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code850.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code850.extra 4))⟩, Sum.inl 3)]

private def code851 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 0, 4].get⟩

private def adj851 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 7, 11], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [3, 10]]

private def witness851 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled851 : Vector Nat 12 := #v[0, 38, 48, 41, 14, 8, 10, 18, 17, 7, 6, 15]

private def vertices851 : Vector code851.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code851.extra 4))⟩]

private def edges851 : List (code851.Vertex × code851.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code851.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code851.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code851.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code851.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code851.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code851.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code851.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code851.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice840" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 840 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 840).take 12 = [[16, 288, 305, 560, 567], [16, 288, 305, 561, 566], [16, 288, 305, 562, 565], [16, 288, 305, 563, 564], [16, 288, 306, 560, 566], [16, 288, 306, 561, 565], [16, 288, 306, 562, 564], [16, 288, 306, 563, 563], [16, 288, 307, 560, 565], [16, 288, 307, 561, 564], [16, 288, 307, 562, 563], [16, 288, 308, 560, 564]] from by decide +kernel) <|
        scoresOn_cons_of_compact code840 adj840 witness840 scaled840 2 vertices840 edges840 [16, 288, 305, 560, 567]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code841 adj841 witness841 scaled841 2 vertices841 edges841 [16, 288, 305, 561, 566]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code842 adj842 witness842 scaled842 2 vertices842 edges842 [16, 288, 305, 562, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code843 adj843 witness843 scaled843 2 vertices843 edges843 [16, 288, 305, 563, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code844 adj844 witness844 scaled844 2 vertices844 edges844 [16, 288, 306, 560, 566]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code845 adj845 witness845 scaled845 6 vertices845 edges845 [16, 288, 306, 561, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code846 adj846 witness846 scaled846 2 vertices846 edges846 [16, 288, 306, 562, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code847 adj847 witness847 scaled847 6 vertices847 edges847 [16, 288, 306, 563, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code848 adj848 witness848 scaled848 2 vertices848 edges848 [16, 288, 307, 560, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code849 adj849 witness849 scaled849 2 vertices849 edges849 [16, 288, 307, 561, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code850 adj850 witness850 scaled850 2 vertices850 edges850 [16, 288, 307, 562, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code851 adj851 witness851 scaled851 2 vertices851 edges851 [16, 288, 308, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At840N12Extra
