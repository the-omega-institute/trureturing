/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At876N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 876 through 887. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At876N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code876 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 2, 2].get⟩

private def adj876 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [5, 8, 10], [1, 5], [7, 9, 11], [2, 3], [1, 7], [4, 6], [2, 9], [4, 8], [2, 11], [4, 10]]

private def witness876 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 2), (4, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled876 : Vector Nat 12 := #v[0, 32, 30, 22, 30, 24, 22, 24, 10, 10, 10, 10]

private def vertices876 : Vector code876.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code876.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code876.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code876.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code876.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code876.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code876.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code876.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code876.extra 4))⟩]

private def edges876 : List (code876.Vertex × code876.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code876.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code876.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code876.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code876.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code876.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code876.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code876.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code876.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code876.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code876.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code876.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code876.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code876.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code876.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code876.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code876.extra 4))⟩, Sum.inl 3)]

private def code877 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 0, 3].get⟩

private def adj877 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 8, 11], [2, 3], [1, 7], [6, 8], [4, 7], [2, 10], [9, 11], [4, 10]]

private def witness877 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled877 : Vector Nat 12 := #v[0, 30, 40, 25, 36, 29, 16, 19, 23, 10, 2, 8]

private def vertices877 : Vector code877.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code877.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code877.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code877.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code877.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code877.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code877.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code877.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code877.extra 4))⟩]

private def edges877 : List (code877.Vertex × code877.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code877.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code877.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code877.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code877.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code877.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code877.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code877.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code877.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code877.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code877.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code877.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code877.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code877.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code877.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code877.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code877.extra 4))⟩, Sum.inl 3)]

private def code878 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 1, 2].get⟩

private def adj878 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [5, 9, 10], [1, 5], [8, 9, 11], [2, 3], [1, 7], [6, 8], [4, 7], [2, 4], [2, 11], [4, 10]]

private def witness878 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled878 : Vector Nat 12 := #v[0, 33, 31, 25, 27, 27, 20, 21, 23, 12, 8, 7]

private def vertices878 : Vector code878.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code878.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code878.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code878.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code878.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code878.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code878.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code878.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code878.extra 4))⟩]

private def edges878 : List (code878.Vertex × code878.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code878.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code878.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code878.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code878.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code878.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code878.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code878.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code878.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code878.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code878.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code878.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code878.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code878.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code878.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code878.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code878.extra 4))⟩, Sum.inl 3)]

private def code879 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 0, 2].get⟩

private def adj879 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [4, 5, 10], [1, 5], [2, 9, 11], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 11], [4, 10]]

private def witness879 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled879 : Vector Nat 12 := #v[0, 34, 36, 28, 31, 30, 18, 18, 20, 22, 5, 4]

private def vertices879 : Vector code879.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code879.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code879.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code879.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code879.extra 4))⟩]

private def edges879 : List (code879.Vertex × code879.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code879.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code879.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code879.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code879.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code879.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code879.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code879.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code879.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code879.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code879.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code879.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code879.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code879.extra 4))⟩, Sum.inl 3)]

private def code880 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 1, 1].get⟩

private def adj880 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [5, 10, 11], [1, 5], [9, 10, 11], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 4], [2, 4]]

private def witness880 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 3), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 3), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (5, 3), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(6, 3), (5, 3), (2, 2), (4, 2), (0, 1), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(3, 1), (2, 1), (5, 3), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (2, 1), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 2), (5, 3), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled880 : Vector Nat 12 := #v[0, 108, 91, 84, 75, 86, 64, 62, 64, 66, 28, 28]

private def vertices880 : Vector code880.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code880.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code880.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code880.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code880.extra 4))⟩]

private def edges880 : List (code880.Vertex × code880.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code880.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code880.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code880.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code880.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code880.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code880.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code880.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code880.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code880.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code880.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code880.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code880.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code880.extra 4))⟩, Sum.inl 3)]

private def code881 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 5, 0, 1].get⟩

private def adj881 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [4, 5, 11], [1, 5], [2, 10, 11], [2, 3], [1, 7], [6, 8], [7, 9], [8, 10], [4, 9], [2, 4]]

private def witness881 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled881 : Vector Nat 12 := #v[0, 38, 29, 29, 25, 29, 23, 21, 21, 21, 22, 0]

private def vertices881 : Vector code881.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code881.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code881.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code881.extra 4))⟩]

private def edges881 : List (code881.Vertex × code881.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code881.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code881.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code881.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code881.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code881.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code881.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code881.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code881.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code881.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code881.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code881.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code881.extra 4))⟩, Sum.inl 3)]

private def code882 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 0, 2].get⟩

private def adj882 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 7], [4, 6, 10], [1, 5], [2, 9, 11], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 11], [4, 10]]

private def witness882 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 2), (5, 2), (1, 1), (4, 2), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled882 : Vector Nat 12 := #v[0, 32, 32, 22, 32, 24, 26, 22, 24, 26, 4, 4]

private def vertices882 : Vector code882.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code882.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code882.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code882.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code882.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code882.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code882.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code882.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code882.extra 4))⟩]

private def edges882 : List (code882.Vertex × code882.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code882.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code882.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code882.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code882.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code882.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code882.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code882.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code882.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code882.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code882.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code882.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code882.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code882.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code882.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code882.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code882.extra 4))⟩, Sum.inl 3)]

private def code883 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 1, 1].get⟩

private def adj883 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 7], [6, 10, 11], [1, 5], [9, 10, 11], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 4], [2, 4]]

private def witness883 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (6, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (5, 3), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 3), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 2), (5, 3), (0, 1), (4, 2), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (4, 1), (5, 3), (4, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (5, 3), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 3), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 2), (4, 1), (1, 1), (5, 3), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled883 : Vector Nat 12 := #v[0, 104, 81, 72, 81, 74, 76, 72, 74, 76, 26, 26]

private def vertices883 : Vector code883.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code883.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code883.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code883.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code883.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code883.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code883.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code883.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code883.extra 4))⟩]

private def edges883 : List (code883.Vertex × code883.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code883.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code883.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code883.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code883.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code883.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code883.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code883.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code883.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code883.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code883.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code883.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code883.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code883.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code883.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code883.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code883.extra 4))⟩, Sum.inl 3)]

private def code884 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 4, 0, 1].get⟩

private def adj884 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 7], [4, 6, 11], [1, 5], [2, 10, 11], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [4, 9], [2, 4]]

private def witness884 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (5, 2), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled884 : Vector Nat 12 := #v[0, 36, 27, 27, 24, 27, 27, 23, 23, 23, 23, 0]

private def vertices884 : Vector code884.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code884.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code884.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code884.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code884.extra 4))⟩]

private def edges884 : List (code884.Vertex × code884.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code884.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code884.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code884.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code884.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code884.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code884.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code884.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code884.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code884.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code884.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code884.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code884.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code884.extra 4))⟩, Sum.inl 3)]

private def code885 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 0, 7].get⟩

private def adj885 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5], [2, 3, 11], [3, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness885 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled885 : Vector Nat 12 := #v[0, 20, 36, 33, 33, 27, 21, 15, 12, 15, 21, 27]

private def vertices885 : Vector code885.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code885.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code885.extra 4))⟩]

private def edges885 : List (code885.Vertex × code885.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code885.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code885.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code885.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code885.extra 4))⟩, Sum.inl 3)]

private def code886 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 1, 6].get⟩

private def adj886 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6], [2, 5, 11], [3, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness886 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled886 : Vector Nat 12 := #v[0, 20, 42, 33, 33, 6, 24, 18, 12, 12, 18, 24]

private def vertices886 : Vector code886.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code886.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code886.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code886.extra 4))⟩]

private def edges886 : List (code886.Vertex × code886.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code886.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code886.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code886.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code886.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code886.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code886.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code886.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code886.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code886.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code886.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code886.extra 4))⟩, Sum.inl 3)]

private def code887 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 2, 5].get⟩

private def adj887 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 6, 11], [3, 6], [4, 5], [3, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness887 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled887 : Vector Nat 12 := #v[0, 20, 45, 35, 35, 6, 6, 21, 13, 9, 13, 21]

private def vertices887 : Vector code887.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code887.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code887.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code887.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code887.extra 4))⟩]

private def edges887 : List (code887.Vertex × code887.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code887.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code887.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code887.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code887.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code887.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code887.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code887.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code887.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code887.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code887.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code887.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code887.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice876" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 876 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 876).take 12 = [[16, 290, 306, 562, 562], [16, 290, 307, 560, 563], [16, 290, 307, 561, 562], [16, 290, 308, 560, 562], [16, 290, 308, 561, 561], [16, 290, 309, 560, 561], [16, 291, 307, 560, 562], [16, 291, 307, 561, 561], [16, 291, 308, 560, 561], [17, 288, 304, 560, 567], [17, 288, 304, 561, 566], [17, 288, 304, 562, 565]] from by decide +kernel) <|
        scoresOn_cons_of_compact code876 adj876 witness876 scaled876 2 vertices876 edges876 [16, 290, 306, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code877 adj877 witness877 scaled877 2 vertices877 edges877 [16, 290, 307, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code878 adj878 witness878 scaled878 2 vertices878 edges878 [16, 290, 307, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code879 adj879 witness879 scaled879 2 vertices879 edges879 [16, 290, 308, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code880 adj880 witness880 scaled880 6 vertices880 edges880 [16, 290, 308, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code881 adj881 witness881 scaled881 2 vertices881 edges881 [16, 290, 309, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code882 adj882 witness882 scaled882 2 vertices882 edges882 [16, 291, 307, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code883 adj883 witness883 scaled883 6 vertices883 edges883 [16, 291, 307, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code884 adj884 witness884 scaled884 2 vertices884 edges884 [16, 291, 308, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code885 adj885 witness885 scaled885 2 vertices885 edges885 [17, 288, 304, 560, 567]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code886 adj886 witness886 scaled886 2 vertices886 edges886 [17, 288, 304, 561, 566]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code887 adj887 witness887 scaled887 2 vertices887 edges887 [17, 288, 304, 562, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At876N12Extra
