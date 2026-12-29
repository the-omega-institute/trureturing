/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At852N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 852 through 863. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At852N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code852 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 1, 3].get⟩

private def adj852 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 8, 9], [7, 8, 11], [1, 5], [4, 6], [5, 7], [3, 6], [2, 3], [2, 10], [9, 11], [3, 10]]

private def witness852 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled852 : Vector Nat 12 := #v[0, 114, 122, 95, 53, 40, 41, 54, 55, 41, 25, 32]

private def vertices852 : Vector code852.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code852.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code852.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code852.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code852.extra 4))⟩]

private def edges852 : List (code852.Vertex × code852.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code852.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code852.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code852.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code852.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code852.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code852.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code852.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code852.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code852.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code852.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code852.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code852.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code852.extra 4))⟩, Sum.inl 3)]

private def code853 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 2, 2].get⟩

private def adj853 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 8, 10], [7, 9, 11], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [3, 8], [2, 11], [3, 10]]

private def witness853 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled853 : Vector Nat 12 := #v[0, 38, 36, 26, 20, 16, 16, 18, 13, 11, 13, 11]

private def vertices853 : Vector code853.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code853.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code853.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code853.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code853.extra 4))⟩]

private def edges853 : List (code853.Vertex × code853.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code853.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code853.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code853.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code853.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code853.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code853.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code853.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code853.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code853.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code853.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code853.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code853.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code853.extra 4))⟩, Sum.inl 3)]

private def code854 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 0, 3].get⟩

private def adj854 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 8, 11], [1, 5], [4, 6], [5, 7], [6, 8], [3, 7], [2, 10], [9, 11], [3, 10]]

private def witness854 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled854 : Vector Nat 12 := #v[0, 41, 45, 39, 20, 13, 11, 15, 22, 10, 2, 8]

private def vertices854 : Vector code854.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code854.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code854.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code854.extra 4))⟩]

private def edges854 : List (code854.Vertex × code854.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code854.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code854.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code854.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code854.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code854.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code854.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code854.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code854.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code854.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code854.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code854.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code854.extra 4))⟩, Sum.inl 3)]

private def code855 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 1, 2].get⟩

private def adj855 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 9, 11], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [3, 7], [2, 11], [3, 10]]

private def witness855 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled855 : Vector Nat 12 := #v[0, 40, 36, 28, 22, 17, 15, 16, 16, 20, 9, 7]

private def vertices855 : Vector code855.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code855.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code855.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code855.extra 4))⟩]

private def edges855 : List (code855.Vertex × code855.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code855.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code855.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code855.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code855.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code855.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code855.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code855.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code855.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code855.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code855.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code855.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code855.extra 4))⟩, Sum.inl 3)]

private def code856 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 0, 2].get⟩

private def adj856 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 10, 11], [1, 5], [4, 6], [5, 7], [6, 8], [7, 11], [2, 10], [3, 9], [3, 8]]

private def witness856 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled856 : Vector Nat 12 := #v[0, 42, 40, 35, 24, 18, 14, 14, 18, 5, 4, 24]

private def vertices856 : Vector code856.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code856.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code856.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code856.extra 2))⟩]

private def edges856 : List (code856.Vertex × code856.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code856.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code856.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code856.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code856.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code856.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code856.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code856.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code856.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code856.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code856.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code856.extra 4))⟩, Sum.inl 3)]

private def code857 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 1, 1].get⟩

private def adj857 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 10, 11], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 11], [2, 3], [3, 9]]

private def witness857 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 3), (3, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 3), (2, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 3), (1, 1), (4, 2), (1, 1), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (4, 2), (5, 3), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (5, 3)], #v[(3, 1), (2, 1), (3, 1), (5, 3), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 2), (3, 1)], #v[(5, 1), (4, 1), (5, 3), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(6, 3), (5, 3), (4, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled857 : Vector Nat 12 := #v[0, 124, 103, 85, 76, 62, 52, 50, 34, 56, 34, 68]

private def vertices857 : Vector code857.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code857.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code857.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code857.extra 2))⟩]

private def edges857 : List (code857.Vertex × code857.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code857.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code857.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code857.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code857.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code857.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code857.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code857.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code857.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code857.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code857.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code857.extra 4))⟩, Sum.inl 3)]

private def code858 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 7, 0, 1].get⟩

private def adj858 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 9, 11], [1, 5], [4, 6], [5, 7], [6, 8], [7, 10], [2, 3], [8, 11], [3, 10]]

private def witness858 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (3, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled858 : Vector Nat 12 := #v[0, 42, 33, 29, 27, 23, 19, 17, 18, 0, 21, 25]

private def vertices858 : Vector code858.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code858.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code858.extra 2))⟩]

private def edges858 : List (code858.Vertex × code858.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code858.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code858.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code858.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code858.extra 4))⟩, Sum.inl 3)]

private def code859 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 0, 6].get⟩

private def adj859 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 5, 11], [1, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness859 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 2), (5, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled859 : Vector Nat 12 := #v[0, 22, 40, 16, 40, 16, 25, 17, 10, 10, 17, 25]

private def vertices859 : Vector code859.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code859.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code859.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code859.extra 4))⟩]

private def edges859 : List (code859.Vertex × code859.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code859.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code859.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code859.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code859.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code859.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code859.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code859.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code859.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code859.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code859.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code859.extra 4))⟩, Sum.inl 3)]

private def code860 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 1, 5].get⟩

private def adj860 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [5, 6, 11], [1, 4], [2, 4], [2, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness860 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 3), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled860 : Vector Nat 12 := #v[0, 82, 107, 56, 107, 56, 43, 63, 41, 31, 41, 63]

private def vertices860 : Vector code860.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code860.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code860.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code860.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code860.extra 4))⟩]

private def edges860 : List (code860.Vertex × code860.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code860.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code860.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code860.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code860.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code860.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code860.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code860.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code860.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code860.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code860.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code860.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code860.extra 4))⟩, Sum.inl 3)]

private def code861 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 2, 4].get⟩

private def adj861 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 7, 11], [1, 4], [2, 7], [4, 6], [2, 9], [8, 10], [9, 11], [4, 10]]

private def witness861 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled861 : Vector Nat 12 := #v[0, 30, 33, 20, 33, 20, 11, 11, 17, 11, 11, 17]

private def vertices861 : Vector code861.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code861.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code861.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code861.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code861.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code861.extra 4))⟩]

private def edges861 : List (code861.Vertex × code861.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code861.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code861.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code861.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code861.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code861.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code861.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code861.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code861.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code861.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code861.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code861.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code861.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code861.extra 4))⟩, Sum.inl 3)]

private def code862 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 3, 3].get⟩

private def adj862 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 6, 9], [1, 2], [5, 8, 11], [1, 4], [2, 7], [6, 8], [4, 7], [2, 10], [9, 11], [4, 10]]

private def witness862 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 3), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (4, 3), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled862 : Vector Nat 12 := #v[0, 92, 99, 62, 99, 62, 41, 32, 41, 41, 32, 41]

private def vertices862 : Vector code862.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code862.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code862.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code862.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code862.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code862.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code862.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code862.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code862.extra 4))⟩]

private def edges862 : List (code862.Vertex × code862.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code862.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code862.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code862.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code862.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code862.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code862.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code862.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code862.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code862.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code862.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code862.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code862.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code862.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code862.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code862.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code862.extra 4))⟩, Sum.inl 3)]

private def code863 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 0, 5].get⟩

private def adj863 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 6, 11], [1, 6], [4, 5], [2, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness863 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled863 : Vector Nat 12 := #v[0, 26, 45, 25, 40, 11, 17, 22, 12, 6, 10, 20]

private def vertices863 : Vector code863.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code863.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code863.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code863.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code863.extra 4))⟩]

private def edges863 : List (code863.Vertex × code863.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code863.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code863.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code863.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code863.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code863.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code863.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code863.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code863.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code863.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code863.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code863.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code863.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice852" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 852 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 852).take 12 = [[16, 288, 308, 561, 563], [16, 288, 308, 562, 562], [16, 288, 309, 560, 563], [16, 288, 309, 561, 562], [16, 288, 310, 560, 562], [16, 288, 310, 561, 561], [16, 288, 311, 560, 561], [16, 289, 305, 560, 566], [16, 289, 305, 561, 565], [16, 289, 305, 562, 564], [16, 289, 305, 563, 563], [16, 289, 306, 560, 565]] from by decide +kernel) <|
        scoresOn_cons_of_compact code852 adj852 witness852 scaled852 6 vertices852 edges852 [16, 288, 308, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code853 adj853 witness853 scaled853 2 vertices853 edges853 [16, 288, 308, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code854 adj854 witness854 scaled854 2 vertices854 edges854 [16, 288, 309, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code855 adj855 witness855 scaled855 2 vertices855 edges855 [16, 288, 309, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code856 adj856 witness856 scaled856 2 vertices856 edges856 [16, 288, 310, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code857 adj857 witness857 scaled857 6 vertices857 edges857 [16, 288, 310, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code858 adj858 witness858 scaled858 2 vertices858 edges858 [16, 288, 311, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code859 adj859 witness859 scaled859 2 vertices859 edges859 [16, 289, 305, 560, 566]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code860 adj860 witness860 scaled860 6 vertices860 edges860 [16, 289, 305, 561, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code861 adj861 witness861 scaled861 2 vertices861 edges861 [16, 289, 305, 562, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code862 adj862 witness862 scaled862 6 vertices862 edges862 [16, 289, 305, 563, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code863 adj863 witness863 scaled863 2 vertices863 edges863 [16, 289, 306, 560, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At852N12Extra
