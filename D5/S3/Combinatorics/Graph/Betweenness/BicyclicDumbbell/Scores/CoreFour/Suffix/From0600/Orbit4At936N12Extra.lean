/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At936N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 936 through 947. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At936N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code936 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 0, 4].get⟩

private def adj936 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 7, 11], [2, 6], [4, 9], [8, 10], [9, 11], [6, 10]]

private def witness936 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 2), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled936 : Vector Nat 12 := #v[0, 20, 50, 36, 33, 24, 33, 24, 16, 5, 5, 16]

private def vertices936 : Vector code936.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code936.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code936.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code936.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code936.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code936.extra 4))⟩]

private def edges936 : List (code936.Vertex × code936.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code936.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code936.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code936.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code936.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code936.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code936.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code936.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code936.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code936.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code936.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code936.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code936.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code936.extra 4))⟩, Sum.inl 3)]

private def code937 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 1, 3].get⟩

private def adj937 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [7, 8, 11], [2, 6], [4, 6], [4, 10], [9, 11], [6, 10]]

private def witness937 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 2), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (4, 3), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled937 : Vector Nat 12 := #v[0, 60, 160, 108, 89, 77, 89, 77, 22, 32, 16, 32]

private def vertices937 : Vector code937.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code937.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code937.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code937.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code937.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code937.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code937.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code937.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code937.extra 4))⟩]

private def edges937 : List (code937.Vertex × code937.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code937.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code937.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code937.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code937.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code937.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code937.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code937.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code937.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code937.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code937.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code937.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code937.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code937.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code937.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code937.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code937.extra 4))⟩, Sum.inl 3)]

private def code938 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 2, 2].get⟩

private def adj938 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 10], [2, 4], [7, 9, 11], [2, 6], [4, 9], [6, 8], [4, 11], [6, 10]]

private def witness938 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled938 : Vector Nat 12 := #v[0, 20, 54, 36, 28, 26, 28, 26, 6, 6, 6, 6]

private def vertices938 : Vector code938.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code938.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code938.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code938.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code938.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code938.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code938.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code938.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code938.extra 4))⟩]

private def edges938 : List (code938.Vertex × code938.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code938.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code938.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code938.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code938.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code938.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code938.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code938.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code938.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code938.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code938.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code938.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code938.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code938.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code938.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code938.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code938.extra 4))⟩, Sum.inl 3)]

private def code939 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 0, 3].get⟩

private def adj939 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 8, 11], [2, 8], [6, 7], [4, 10], [9, 11], [6, 10]]

private def witness939 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled939 : Vector Nat 12 := #v[0, 20, 53, 36, 39, 34, 27, 17, 16, 12, 2, 6]

private def vertices939 : Vector code939.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code939.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code939.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code939.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code939.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code939.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code939.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code939.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code939.extra 4))⟩]

private def edges939 : List (code939.Vertex × code939.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code939.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code939.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code939.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code939.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code939.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code939.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code939.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code939.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code939.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code939.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code939.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code939.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code939.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code939.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code939.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code939.extra 4))⟩, Sum.inl 3)]

private def code940 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 1, 2].get⟩

private def adj940 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 10], [2, 4], [8, 9, 11], [2, 8], [6, 7], [4, 6], [4, 11], [6, 10]]

private def witness940 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled940 : Vector Nat 12 := #v[0, 20, 55, 36, 31, 31, 19, 22, 19, 6, 8, 5]

private def vertices940 : Vector code940.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code940.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code940.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code940.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code940.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code940.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code940.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code940.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code940.extra 4))⟩]

private def edges940 : List (code940.Vertex × code940.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code940.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code940.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code940.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code940.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code940.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code940.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code940.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code940.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code940.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code940.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code940.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code940.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code940.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code940.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code940.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code940.extra 4))⟩, Sum.inl 3)]

private def code941 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 0, 2].get⟩

private def adj941 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 10], [2, 4], [4, 9, 11], [2, 8], [7, 9], [6, 8], [4, 11], [6, 10]]

private def witness941 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 2), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled941 : Vector Nat 12 := #v[0, 20, 56, 36, 37, 36, 22, 18, 14, 12, 6, 3]

private def vertices941 : Vector code941.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code941.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code941.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code941.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code941.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code941.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code941.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code941.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code941.extra 4))⟩]

private def edges941 : List (code941.Vertex × code941.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code941.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code941.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code941.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code941.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code941.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code941.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code941.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code941.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code941.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code941.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code941.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code941.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code941.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code941.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code941.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code941.extra 4))⟩, Sum.inl 3)]

private def code942 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 1, 1].get⟩

private def adj942 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 10, 11], [2, 4], [9, 10, 11], [2, 8], [7, 9], [6, 8], [4, 6], [4, 6]]

private def witness942 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 3), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 3), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 3), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(7, 3), (6, 3), (4, 3), (5, 3), (2, 2), (3, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (4, 3), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled942 : Vector Nat 12 := #v[0, 60, 172, 108, 95, 102, 47, 66, 52, 42, 21, 21]

private def vertices942 : Vector code942.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code942.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code942.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code942.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code942.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code942.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code942.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code942.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code942.extra 4))⟩]

private def edges942 : List (code942.Vertex × code942.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code942.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code942.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code942.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code942.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code942.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code942.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code942.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code942.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code942.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code942.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code942.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code942.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code942.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code942.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code942.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code942.extra 4))⟩, Sum.inl 3)]

private def code943 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 4, 0, 1].get⟩

private def adj943 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 11], [2, 4], [4, 10, 11], [2, 8], [7, 9], [8, 10], [6, 9], [4, 6]]

private def witness943 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled943 : Vector Nat 12 := #v[0, 20, 59, 36, 30, 34, 18, 24, 18, 14, 13, 0]

private def vertices943 : Vector code943.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code943.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code943.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code943.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code943.extra 4))⟩]

private def edges943 : List (code943.Vertex × code943.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code943.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code943.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code943.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code943.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code943.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code943.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code943.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code943.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code943.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code943.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code943.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code943.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code943.extra 4))⟩, Sum.inl 3)]

private def code944 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 0, 2].get⟩

private def adj944 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 10], [2, 7], [4, 9, 11], [4, 5], [2, 9], [6, 8], [4, 11], [6, 10]]

private def witness944 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 2), (2, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 2), (4, 2), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled944 : Vector Nat 12 := #v[0, 20, 54, 36, 25, 26, 25, 24, 26, 24, 3, 3]

private def vertices944 : Vector code944.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code944.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code944.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code944.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code944.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code944.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code944.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code944.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code944.extra 4))⟩]

private def edges944 : List (code944.Vertex × code944.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code944.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code944.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code944.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code944.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code944.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code944.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code944.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code944.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code944.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code944.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code944.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code944.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code944.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code944.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code944.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code944.extra 4))⟩, Sum.inl 3)]

private def code945 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 1, 1].get⟩

private def adj945 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 10, 11], [2, 7], [9, 10, 11], [4, 5], [2, 9], [6, 8], [4, 6], [4, 6]]

private def witness945 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 2), (4, 3), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 3), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (3, 1), (1, 1), (4, 3), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled945 : Vector Nat 12 := #v[0, 60, 168, 108, 65, 82, 65, 72, 82, 72, 15, 15]

private def vertices945 : Vector code945.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code945.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code945.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code945.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code945.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code945.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code945.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code945.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code945.extra 4))⟩]

private def edges945 : List (code945.Vertex × code945.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code945.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code945.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code945.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code945.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code945.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code945.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code945.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code945.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code945.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code945.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code945.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code945.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code945.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code945.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code945.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code945.extra 4))⟩, Sum.inl 3)]

private def code946 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 3, 0, 1].get⟩

private def adj946 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 11], [2, 7], [4, 10, 11], [4, 5], [2, 9], [8, 10], [6, 9], [4, 6]]

private def witness946 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 2), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled946 : Vector Nat 12 := #v[0, 20, 57, 36, 24, 32, 15, 28, 24, 20, 16, 0]

private def vertices946 : Vector code946.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code946.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code946.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code946.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code946.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code946.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code946.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code946.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code946.extra 4))⟩]

private def edges946 : List (code946.Vertex × code946.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code946.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code946.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code946.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code946.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code946.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code946.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code946.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code946.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code946.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code946.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code946.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code946.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code946.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code946.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code946.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code946.extra 4))⟩, Sum.inl 3)]

private def code947 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 0, 5].get⟩

private def adj947 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 5, 7], [2, 4, 11], [2, 3], [4, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness947 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled947 : Vector Nat 12 := #v[0, 20, 56, 36, 31, 31, 48, 21, 11, 6, 11, 21]

private def vertices947 : Vector code947.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code947.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code947.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code947.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code947.extra 4))⟩]

private def edges947 : List (code947.Vertex × code947.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code947.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code947.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code947.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code947.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code947.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code947.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code947.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code947.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code947.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code947.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code947.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code947.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice936" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 936 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 936).take 12 = [[18, 289, 305, 560, 564], [18, 289, 305, 561, 563], [18, 289, 305, 562, 562], [18, 289, 306, 560, 563], [18, 289, 306, 561, 562], [18, 289, 307, 560, 562], [18, 289, 307, 561, 561], [18, 289, 308, 560, 561], [18, 290, 306, 560, 562], [18, 290, 306, 561, 561], [18, 290, 307, 560, 561], [19, 288, 304, 560, 565]] from by decide +kernel) <|
        scoresOn_cons_of_compact code936 adj936 witness936 scaled936 2 vertices936 edges936 [18, 289, 305, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code937 adj937 witness937 scaled937 6 vertices937 edges937 [18, 289, 305, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code938 adj938 witness938 scaled938 2 vertices938 edges938 [18, 289, 305, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code939 adj939 witness939 scaled939 2 vertices939 edges939 [18, 289, 306, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code940 adj940 witness940 scaled940 2 vertices940 edges940 [18, 289, 306, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code941 adj941 witness941 scaled941 2 vertices941 edges941 [18, 289, 307, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code942 adj942 witness942 scaled942 6 vertices942 edges942 [18, 289, 307, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code943 adj943 witness943 scaled943 2 vertices943 edges943 [18, 289, 308, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code944 adj944 witness944 scaled944 2 vertices944 edges944 [18, 290, 306, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code945 adj945 witness945 scaled945 6 vertices945 edges945 [18, 290, 306, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code946 adj946 witness946 scaled946 2 vertices946 edges946 [18, 290, 307, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code947 adj947 witness947 scaled947 2 vertices947 edges947 [19, 288, 304, 560, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At936N12Extra
