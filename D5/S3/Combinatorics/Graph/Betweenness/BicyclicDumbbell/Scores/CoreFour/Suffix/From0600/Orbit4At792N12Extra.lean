/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At792N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 792 through 803. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At792N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code792 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 1, 1].get⟩

private def adj792 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 10], [2, 3], [8, 9, 10], [2, 7], [6, 8], [5, 7], [3, 5], [3, 5]]

private def witness792 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 3), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 3), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(6, 3), (5, 3), (4, 3), (2, 2), (3, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (4, 3), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled792 : Vector Nat 11 := #v[0, 54, 124, 79, 80, 47, 52, 44, 40, 19, 19]

private def vertices792 : Vector code792.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code792.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code792.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code792.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code792.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code792.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code792.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code792.extra 4))⟩]

private def edges792 : List (code792.Vertex × code792.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code792.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code792.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code792.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code792.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code792.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code792.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code792.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code792.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code792.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code792.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code792.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code792.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code792.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code792.extra 4))⟩, Sum.inl 3)]

private def code793 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 0, 1].get⟩

private def adj793 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 10], [2, 3], [3, 9, 10], [2, 7], [6, 8], [7, 9], [5, 8], [3, 5]]

private def witness793 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled793 : Vector Nat 11 := #v[0, 18, 43, 25, 27, 17, 19, 15, 13, 13, 0]

private def vertices793 : Vector code793.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code793.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code793.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code793.extra 4))⟩]

private def edges793 : List (code793.Vertex × code793.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code793.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code793.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code793.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code793.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code793.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code793.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code793.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code793.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code793.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code793.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code793.extra 4))⟩, Sum.inl 3)]

private def code794 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 0, 2].get⟩

private def adj794 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 8, 10], [3, 4], [2, 8], [5, 7], [3, 10], [5, 9]]

private def witness794 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 2), (4, 2), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled794 : Vector Nat 11 := #v[0, 18, 38, 23, 20, 23, 20, 20, 20, 3, 3]

private def vertices794 : Vector code794.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code794.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code794.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code794.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code794.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code794.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code794.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code794.extra 4))⟩]

private def edges794 : List (code794.Vertex × code794.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code794.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code794.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code794.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code794.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code794.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code794.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code794.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code794.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code794.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code794.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code794.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code794.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code794.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code794.extra 4))⟩, Sum.inl 3)]

private def code795 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 1, 1].get⟩

private def adj795 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 10], [2, 6], [8, 9, 10], [3, 4], [2, 8], [5, 7], [3, 5], [3, 5]]

private def witness795 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 2), (4, 3), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 3), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (3, 1), (1, 1), (4, 3), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled795 : Vector Nat 11 := #v[0, 54, 120, 59, 64, 59, 60, 64, 60, 15, 15]

private def vertices795 : Vector code795.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code795.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code795.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code795.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code795.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code795.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code795.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code795.extra 4))⟩]

private def edges795 : List (code795.Vertex × code795.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code795.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code795.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code795.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code795.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code795.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code795.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code795.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code795.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code795.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code795.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code795.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code795.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code795.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code795.extra 4))⟩, Sum.inl 3)]

private def code796 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 0, 1].get⟩

private def adj796 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 10], [2, 6], [3, 9, 10], [3, 4], [2, 8], [7, 9], [5, 8], [3, 5]]

private def witness796 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled796 : Vector Nat 11 := #v[0, 18, 41, 21, 25, 15, 23, 19, 17, 15, 0]

private def vertices796 : Vector code796.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code796.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code796.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code796.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code796.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code796.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code796.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code796.extra 4))⟩]

private def edges796 : List (code796.Vertex × code796.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code796.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code796.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code796.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code796.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code796.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code796.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code796.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code796.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code796.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code796.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code796.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code796.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code796.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code796.extra 4))⟩, Sum.inl 3)]

private def code797 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 0, 5].get⟩

private def adj797 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6], [2, 4, 10], [4, 7], [6, 8], [7, 9], [8, 10], [5, 9]]

private def witness797 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled797 : Vector Nat 11 := #v[0, 18, 42, 32, 26, 26, 18, 10, 6, 10, 18]

private def vertices797 : Vector code797.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code797.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code797.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code797.extra 4))⟩]

private def edges797 : List (code797.Vertex × code797.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code797.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code797.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code797.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code797.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code797.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code797.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code797.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code797.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code797.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code797.extra 4))⟩, Sum.inl 3)]

private def code798 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 1, 4].get⟩

private def adj798 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7], [2, 6, 10], [4, 5], [4, 8], [7, 9], [8, 10], [5, 9]]

private def witness798 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled798 : Vector Nat 11 := #v[0, 18, 45, 32, 26, 26, 3, 14, 6, 6, 14]

private def vertices798 : Vector code798.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code798.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code798.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code798.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code798.extra 4))⟩]

private def edges798 : List (code798.Vertex × code798.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code798.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code798.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code798.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code798.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code798.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code798.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code798.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code798.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code798.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code798.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code798.extra 4))⟩, Sum.inl 3)]

private def code799 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 2, 3].get⟩

private def adj799 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 7, 10], [4, 7], [5, 6], [4, 9], [8, 10], [5, 9]]

private def witness799 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled799 : Vector Nat 11 := #v[0, 18, 46, 32, 27, 27, 4, 4, 9, 4, 9]

private def vertices799 : Vector code799.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code799.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code799.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code799.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code799.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code799.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code799.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code799.extra 4))⟩]

private def edges799 : List (code799.Vertex × code799.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code799.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code799.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code799.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code799.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code799.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code799.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code799.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code799.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code799.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code799.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code799.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code799.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code799.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code799.extra 4))⟩, Sum.inl 3)]

private def code800 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 0, 4].get⟩

private def adj800 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 6, 10], [2, 5], [4, 8], [7, 9], [8, 10], [5, 9]]

private def witness800 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (4, 3), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 3), (6, 3), (4, 3), (5, 3), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled800 : Vector Nat 11 := #v[0, 54, 134, 96, 110, 74, 32, 48, 20, 14, 36]

private def vertices800 : Vector code800.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code800.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code800.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code800.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code800.extra 4))⟩]

private def edges800 : List (code800.Vertex × code800.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code800.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code800.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code800.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code800.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code800.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code800.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code800.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code800.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code800.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code800.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code800.extra 4))⟩, Sum.inl 3)]

private def code801 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 1, 3].get⟩

private def adj801 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [6, 7, 10], [2, 5], [4, 5], [4, 9], [8, 10], [5, 9]]

private def witness801 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled801 : Vector Nat 11 := #v[0, 18, 46, 32, 30, 18, 16, 4, 12, 4, 6]

private def vertices801 : Vector code801.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code801.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code801.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code801.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code801.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code801.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code801.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code801.extra 4))⟩]

private def edges801 : List (code801.Vertex × code801.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code801.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code801.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code801.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code801.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code801.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code801.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code801.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code801.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code801.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code801.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code801.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code801.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code801.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code801.extra 4))⟩, Sum.inl 3)]

private def code802 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 2, 2].get⟩

private def adj802 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 8, 10], [2, 5], [4, 8], [5, 7], [4, 10], [5, 9]]

private def witness802 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 3), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 3), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled802 : Vector Nat 11 := #v[0, 54, 140, 96, 90, 54, 50, 23, 14, 23, 14]

private def vertices802 : Vector code802.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code802.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code802.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code802.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code802.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code802.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code802.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code802.extra 4))⟩]

private def edges802 : List (code802.Vertex × code802.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code802.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code802.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code802.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code802.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code802.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code802.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code802.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code802.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code802.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code802.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code802.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code802.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code802.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code802.extra 4))⟩, Sum.inl 3)]

private def code803 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 0, 3].get⟩

private def adj803 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 7, 10], [2, 7], [5, 6], [4, 9], [8, 10], [5, 9]]

private def witness803 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled803 : Vector Nat 11 := #v[0, 18, 47, 32, 39, 21, 8, 5, 11, 2, 5]

private def vertices803 : Vector code803.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code803.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code803.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code803.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code803.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code803.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code803.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code803.extra 4))⟩]

private def edges803 : List (code803.Vertex × code803.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code803.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code803.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code803.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code803.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code803.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code803.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code803.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code803.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code803.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code803.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code803.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code803.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code803.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code803.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice792" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 792 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 792).take 12 = [[17, 289, 307, 561, 561], [17, 289, 308, 560, 561], [17, 290, 306, 560, 562], [17, 290, 306, 561, 561], [17, 290, 307, 560, 561], [18, 288, 304, 560, 565], [18, 288, 304, 561, 564], [18, 288, 304, 562, 563], [18, 288, 305, 560, 564], [18, 288, 305, 561, 563], [18, 288, 305, 562, 562], [18, 288, 306, 560, 563]] from by decide +kernel) <|
        scoresOn_cons_of_compact code792 adj792 witness792 scaled792 6 vertices792 edges792 [17, 289, 307, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code793 adj793 witness793 scaled793 2 vertices793 edges793 [17, 289, 308, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code794 adj794 witness794 scaled794 2 vertices794 edges794 [17, 290, 306, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code795 adj795 witness795 scaled795 6 vertices795 edges795 [17, 290, 306, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code796 adj796 witness796 scaled796 2 vertices796 edges796 [17, 290, 307, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code797 adj797 witness797 scaled797 2 vertices797 edges797 [18, 288, 304, 560, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code798 adj798 witness798 scaled798 2 vertices798 edges798 [18, 288, 304, 561, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code799 adj799 witness799 scaled799 2 vertices799 edges799 [18, 288, 304, 562, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code800 adj800 witness800 scaled800 6 vertices800 edges800 [18, 288, 305, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code801 adj801 witness801 scaled801 2 vertices801 edges801 [18, 288, 305, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code802 adj802 witness802 scaled802 6 vertices802 edges802 [18, 288, 305, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code803 adj803 witness803 scaled803 2 vertices803 edges803 [18, 288, 306, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At792N12Extra
