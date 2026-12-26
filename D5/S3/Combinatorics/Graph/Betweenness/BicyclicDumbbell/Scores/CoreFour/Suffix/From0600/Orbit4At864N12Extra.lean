/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At864N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 864 through 875. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At864N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code864 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 1, 4].get⟩

private def adj864 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [6, 7, 11], [1, 6], [4, 5], [2, 4], [2, 9], [8, 10], [9, 11], [4, 10]]

private def witness864 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled864 : Vector Nat 12 := #v[0, 29, 37, 23, 33, 16, 19, 14, 17, 10, 9, 15]

private def vertices864 : Vector code864.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code864.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code864.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code864.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code864.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code864.extra 4))⟩]

private def edges864 : List (code864.Vertex × code864.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code864.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code864.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code864.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code864.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code864.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code864.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code864.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code864.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code864.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code864.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code864.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code864.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code864.extra 4))⟩, Sum.inl 3)]

private def code865 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 2, 3].get⟩

private def adj865 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 8, 11], [1, 6], [4, 5], [2, 8], [4, 7], [2, 10], [9, 11], [4, 10]]

private def witness865 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled865 : Vector Nat 12 := #v[0, 31, 34, 24, 30, 18, 20, 12, 11, 14, 10, 12]

private def vertices865 : Vector code865.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code865.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code865.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code865.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code865.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code865.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code865.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code865.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code865.extra 4))⟩]

private def edges865 : List (code865.Vertex × code865.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code865.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code865.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code865.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code865.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code865.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code865.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code865.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code865.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code865.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code865.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code865.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code865.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code865.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code865.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code865.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code865.extra 4))⟩, Sum.inl 3)]

private def code866 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 0, 4].get⟩

private def adj866 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 7, 11], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [9, 11], [4, 10]]

private def witness866 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled866 : Vector Nat 12 := #v[0, 30, 46, 30, 39, 10, 12, 18, 17, 7, 6, 15]

private def vertices866 : Vector code866.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code866.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code866.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code866.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code866.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code866.extra 4))⟩]

private def edges866 : List (code866.Vertex × code866.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code866.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code866.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code866.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code866.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code866.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code866.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code866.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code866.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code866.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code866.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code866.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code866.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code866.extra 4))⟩, Sum.inl 3)]

private def code867 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 1, 3].get⟩

private def adj867 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [7, 8, 11], [1, 6], [5, 7], [4, 6], [2, 4], [2, 10], [9, 11], [4, 10]]

private def witness867 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 3), (5, 3), (3, 2), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled867 : Vector Nat 12 := #v[0, 98, 114, 85, 93, 48, 49, 59, 48, 40, 24, 32]

private def vertices867 : Vector code867.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code867.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code867.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code867.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code867.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code867.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code867.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code867.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code867.extra 4))⟩]

private def edges867 : List (code867.Vertex × code867.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code867.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code867.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code867.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code867.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code867.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code867.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code867.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code867.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code867.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code867.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code867.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code867.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code867.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code867.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code867.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code867.extra 4))⟩, Sum.inl 3)]

private def code868 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 2, 2].get⟩

private def adj868 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 8, 10], [1, 2], [7, 9, 11], [1, 6], [5, 7], [4, 6], [2, 9], [4, 8], [2, 11], [4, 10]]

private def witness868 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 2), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled868 : Vector Nat 12 := #v[0, 34, 34, 28, 26, 18, 18, 20, 12, 10, 12, 10]

private def vertices868 : Vector code868.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code868.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code868.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code868.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code868.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code868.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code868.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code868.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code868.extra 4))⟩]

private def edges868 : List (code868.Vertex × code868.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code868.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code868.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code868.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code868.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code868.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code868.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code868.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code868.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code868.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code868.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code868.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code868.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code868.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code868.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code868.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code868.extra 4))⟩, Sum.inl 3)]

private def code869 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 0, 3].get⟩

private def adj869 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 8, 11], [1, 6], [5, 7], [6, 8], [4, 7], [2, 10], [9, 11], [4, 10]]

private def witness869 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled869 : Vector Nat 12 := #v[0, 35, 43, 32, 37, 15, 13, 16, 21, 10, 2, 8]

private def vertices869 : Vector code869.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code869.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code869.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code869.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code869.extra 4))⟩]

private def edges869 : List (code869.Vertex × code869.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code869.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code869.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code869.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code869.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code869.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code869.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code869.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code869.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code869.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code869.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code869.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code869.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code869.extra 4))⟩, Sum.inl 3)]

private def code870 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 1, 2].get⟩

private def adj870 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 9, 10], [1, 2], [8, 9, 11], [1, 6], [5, 7], [6, 8], [4, 7], [2, 4], [2, 11], [4, 10]]

private def witness870 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled870 : Vector Nat 12 := #v[0, 36, 34, 30, 26, 19, 17, 18, 20, 14, 9, 7]

private def vertices870 : Vector code870.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code870.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code870.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code870.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code870.extra 4))⟩]

private def edges870 : List (code870.Vertex × code870.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code870.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code870.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code870.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code870.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code870.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code870.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code870.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code870.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code870.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code870.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code870.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code870.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code870.extra 4))⟩, Sum.inl 3)]

private def code871 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 0, 2].get⟩

private def adj871 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 9, 11], [1, 6], [5, 7], [6, 8], [7, 9], [4, 8], [2, 11], [4, 10]]

private def witness871 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled871 : Vector Nat 12 := #v[0, 38, 38, 32, 33, 20, 16, 16, 18, 22, 5, 4]

private def vertices871 : Vector code871.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code871.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code871.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code871.extra 4))⟩]

private def edges871 : List (code871.Vertex × code871.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code871.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code871.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code871.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code871.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code871.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code871.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code871.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code871.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code871.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code871.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code871.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code871.extra 4))⟩, Sum.inl 3)]

private def code872 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 1, 1].get⟩

private def adj872 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [9, 10, 11], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [4, 8], [2, 4]]

private def witness872 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 3), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 3), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 3), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 3), (2, 1), (4, 2), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 3), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (5, 2)], #v[(4, 1), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 3), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(6, 3), (5, 3), (3, 2), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled872 : Vector Nat 12 := #v[0, 116, 97, 92, 79, 68, 58, 56, 58, 31, 64, 31]

private def vertices872 : Vector code872.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code872.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code872.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code872.extra 4))⟩]

private def edges872 : List (code872.Vertex × code872.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code872.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code872.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code872.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code872.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code872.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code872.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code872.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code872.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code872.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code872.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code872.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code872.extra 4))⟩, Sum.inl 3)]

private def code873 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 6, 0, 1].get⟩

private def adj873 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 10, 11], [1, 6], [5, 7], [6, 8], [7, 9], [8, 11], [2, 4], [4, 9]]

private def witness873 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled873 : Vector Nat 12 := #v[0, 40, 31, 31, 27, 25, 21, 19, 19, 20, 0, 23]

private def vertices873 : Vector code873.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code873.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code873.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code873.extra 2))⟩]

private def edges873 : List (code873.Vertex × code873.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code873.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code873.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code873.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code873.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code873.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code873.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code873.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code873.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code873.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code873.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code873.extra 4))⟩, Sum.inl 3)]

private def code874 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 0, 4].get⟩

private def adj874 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 7, 11], [2, 3], [1, 7], [4, 6], [2, 9], [8, 10], [9, 11], [4, 10]]

private def witness874 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 2), (5, 2), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled874 : Vector Nat 12 := #v[0, 26, 40, 18, 40, 24, 18, 24, 16, 6, 6, 16]

private def vertices874 : Vector code874.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code874.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code874.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code874.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code874.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code874.extra 4))⟩]

private def edges874 : List (code874.Vertex × code874.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code874.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code874.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code874.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code874.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code874.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code874.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code874.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code874.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code874.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code874.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code874.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code874.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code874.extra 4))⟩, Sum.inl 3)]

private def code875 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 1, 3].get⟩

private def adj875 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [7, 8, 11], [2, 3], [1, 7], [4, 6], [2, 4], [2, 10], [9, 11], [4, 10]]

private def witness875 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 2), (5, 3), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled875 : Vector Nat 12 := #v[0, 91, 101, 62, 101, 72, 62, 72, 43, 35, 22, 35]

private def vertices875 : Vector code875.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code875.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code875.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code875.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code875.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code875.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code875.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code875.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code875.extra 4))⟩]

private def edges875 : List (code875.Vertex × code875.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code875.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code875.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code875.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code875.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code875.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code875.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code875.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code875.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code875.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code875.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code875.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code875.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code875.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code875.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code875.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code875.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice864" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 864 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 864).take 12 = [[16, 289, 306, 561, 564], [16, 289, 306, 562, 563], [16, 289, 307, 560, 564], [16, 289, 307, 561, 563], [16, 289, 307, 562, 562], [16, 289, 308, 560, 563], [16, 289, 308, 561, 562], [16, 289, 309, 560, 562], [16, 289, 309, 561, 561], [16, 289, 310, 560, 561], [16, 290, 306, 560, 564], [16, 290, 306, 561, 563]] from by decide +kernel) <|
        scoresOn_cons_of_compact code864 adj864 witness864 scaled864 2 vertices864 edges864 [16, 289, 306, 561, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code865 adj865 witness865 scaled865 2 vertices865 edges865 [16, 289, 306, 562, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code866 adj866 witness866 scaled866 2 vertices866 edges866 [16, 289, 307, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code867 adj867 witness867 scaled867 6 vertices867 edges867 [16, 289, 307, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code868 adj868 witness868 scaled868 2 vertices868 edges868 [16, 289, 307, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code869 adj869 witness869 scaled869 2 vertices869 edges869 [16, 289, 308, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code870 adj870 witness870 scaled870 2 vertices870 edges870 [16, 289, 308, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code871 adj871 witness871 scaled871 2 vertices871 edges871 [16, 289, 309, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code872 adj872 witness872 scaled872 6 vertices872 edges872 [16, 289, 309, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code873 adj873 witness873 scaled873 2 vertices873 edges873 [16, 289, 310, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code874 adj874 witness874 scaled874 2 vertices874 edges874 [16, 290, 306, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code875 adj875 witness875 scaled875 6 vertices875 edges875 [16, 290, 306, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At864N12Extra
