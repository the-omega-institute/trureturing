/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At708N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 708 through 719. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At708N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code708 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 0, 3].get⟩

private def adj708 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 6, 9], [2, 5], [3, 8], [7, 9], [5, 8]]

private def witness708 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled708 : Vector Nat 10 := #v[0, 16, 30, 21, 15, 21, 15, 7, 2, 7]

private def vertices708 : Vector code708.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code708.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code708.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code708.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code708.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code708.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code708.extra 4))⟩]

private def edges708 : List (code708.Vertex × code708.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code708.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code708.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code708.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code708.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code708.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code708.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code708.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code708.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code708.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code708.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code708.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code708.extra 4))⟩, Sum.inl 3)]

private def code709 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 1, 2].get⟩

private def adj709 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [6, 7, 9], [2, 5], [3, 5], [3, 9], [5, 8]]

private def witness709 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled709 : Vector Nat 10 := #v[0, 16, 32, 18, 16, 18, 16, 4, 4, 4]

private def vertices709 : Vector code709.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code709.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code709.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code709.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code709.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code709.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code709.extra 4))⟩]

private def edges709 : List (code709.Vertex × code709.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code709.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code709.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code709.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code709.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code709.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code709.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code709.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code709.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code709.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code709.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code709.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code709.extra 4))⟩, Sum.inl 3)]

private def code710 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 0, 2].get⟩

private def adj710 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 7, 9], [2, 7], [5, 6], [3, 9], [5, 8]]

private def witness710 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(6, 3), (5, 3), (4, 3), (2, 2), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled710 : Vector Nat 10 := #v[0, 48, 98, 70, 62, 52, 36, 34, 12, 8]

private def vertices710 : Vector code710.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code710.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code710.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code710.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code710.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code710.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code710.extra 4))⟩]

private def edges710 : List (code710.Vertex × code710.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code710.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code710.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code710.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code710.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code710.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code710.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code710.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code710.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code710.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code710.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code710.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code710.extra 4))⟩, Sum.inl 3)]

private def code711 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 1, 1].get⟩

private def adj711 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [7, 8, 9], [2, 7], [5, 6], [3, 5], [3, 5]]

private def witness711 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled711 : Vector Nat 10 := #v[0, 16, 34, 19, 20, 11, 14, 12, 3, 3]

private def vertices711 : Vector code711.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code711.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code711.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code711.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code711.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code711.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code711.extra 4))⟩]

private def edges711 : List (code711.Vertex × code711.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code711.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code711.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code711.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code711.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code711.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code711.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code711.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code711.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code711.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code711.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code711.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code711.extra 4))⟩, Sum.inl 3)]

private def code712 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 0, 1].get⟩

private def adj712 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 8, 9], [2, 7], [6, 8], [5, 7], [3, 5]]

private def witness712 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled712 : Vector Nat 10 := #v[0, 16, 35, 19, 21, 11, 14, 11, 9, 0]

private def vertices712 : Vector code712.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code712.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code712.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code712.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code712.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code712.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code712.extra 4))⟩]

private def edges712 : List (code712.Vertex × code712.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code712.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code712.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code712.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code712.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code712.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code712.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code712.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code712.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code712.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code712.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code712.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code712.extra 4))⟩, Sum.inl 3)]

private def code713 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 0, 1].get⟩

private def adj713 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 8, 9], [3, 4], [2, 8], [5, 7], [3, 5]]

private def witness713 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled713 : Vector Nat 10 := #v[0, 16, 34, 13, 17, 13, 15, 17, 15, 0]

private def vertices713 : Vector code713.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code713.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code713.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code713.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code713.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code713.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code713.extra 4))⟩]

private def edges713 : List (code713.Vertex × code713.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code713.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code713.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code713.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code713.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code713.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code713.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code713.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code713.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code713.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code713.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code713.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code713.extra 4))⟩, Sum.inl 3)]

private def code714 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 0, 4].get⟩

private def adj714 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6], [2, 4, 9], [4, 7], [6, 8], [7, 9], [5, 8]]

private def witness714 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled714 : Vector Nat 10 := #v[0, 16, 36, 28, 20, 20, 12, 4, 4, 12]

private def vertices714 : Vector code714.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code714.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code714.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code714.extra 4))⟩]

private def edges714 : List (code714.Vertex × code714.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code714.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code714.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code714.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code714.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code714.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code714.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code714.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code714.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code714.extra 4))⟩, Sum.inl 3)]

private def code715 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 1, 3].get⟩

private def adj715 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7], [2, 6, 9], [4, 5], [4, 8], [7, 9], [5, 8]]

private def witness715 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 3), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled715 : Vector Nat 10 := #v[0, 48, 115, 84, 61, 61, 7, 23, 10, 23]

private def vertices715 : Vector code715.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code715.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code715.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code715.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code715.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code715.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code715.extra 4))⟩]

private def edges715 : List (code715.Vertex × code715.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code715.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code715.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code715.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code715.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code715.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code715.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code715.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code715.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code715.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code715.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code715.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code715.extra 4))⟩, Sum.inl 3)]

private def code716 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 2, 2].get⟩

private def adj716 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 7, 9], [4, 7], [5, 6], [4, 9], [5, 8]]

private def witness716 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled716 : Vector Nat 10 := #v[0, 16, 38, 28, 20, 20, 3, 3, 3, 3]

private def vertices716 : Vector code716.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code716.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code716.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code716.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code716.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code716.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code716.extra 4))⟩]

private def edges716 : List (code716.Vertex × code716.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code716.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code716.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code716.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code716.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code716.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code716.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code716.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code716.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code716.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code716.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code716.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code716.extra 4))⟩, Sum.inl 3)]

private def code717 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 0, 3].get⟩

private def adj717 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 6, 9], [2, 5], [4, 8], [7, 9], [5, 8]]

private def witness717 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled717 : Vector Nat 10 := #v[0, 16, 38, 28, 28, 16, 8, 10, 2, 4]

private def vertices717 : Vector code717.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code717.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code717.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code717.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code717.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code717.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code717.extra 4))⟩]

private def edges717 : List (code717.Vertex × code717.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code717.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code717.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code717.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code717.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code717.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code717.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code717.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code717.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code717.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code717.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code717.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code717.extra 4))⟩, Sum.inl 3)]

private def code718 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 1, 2].get⟩

private def adj718 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [6, 7, 9], [2, 5], [4, 5], [4, 9], [5, 8]]

private def witness718 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled718 : Vector Nat 10 := #v[0, 16, 39, 28, 23, 11, 12, 2, 6, 3]

private def vertices718 : Vector code718.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code718.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code718.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code718.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code718.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code718.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code718.extra 4))⟩]

private def edges718 : List (code718.Vertex × code718.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code718.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code718.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code718.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code718.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code718.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code718.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code718.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code718.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code718.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code718.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code718.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code718.extra 4))⟩, Sum.inl 3)]

private def code719 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 0, 2].get⟩

private def adj719 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 7, 9], [2, 7], [5, 6], [4, 9], [5, 8]]

private def witness719 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (3, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled719 : Vector Nat 10 := #v[0, 16, 40, 28, 28, 13, 8, 4, 5, 2]

private def vertices719 : Vector code719.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code719.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code719.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code719.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code719.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code719.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code719.extra 4))⟩]

private def edges719 : List (code719.Vertex × code719.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code719.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code719.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code719.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code719.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code719.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code719.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code719.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code719.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code719.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code719.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code719.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code719.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice708" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 708 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 708).take 12 = [[17, 289, 305, 560, 563], [17, 289, 305, 561, 562], [17, 289, 306, 560, 562], [17, 289, 306, 561, 561], [17, 289, 307, 560, 561], [17, 290, 306, 560, 561], [18, 288, 304, 560, 564], [18, 288, 304, 561, 563], [18, 288, 304, 562, 562], [18, 288, 305, 560, 563], [18, 288, 305, 561, 562], [18, 288, 306, 560, 562]] from by decide +kernel) <|
        scoresOn_cons_of_compact code708 adj708 witness708 scaled708 2 vertices708 edges708 [17, 289, 305, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code709 adj709 witness709 scaled709 2 vertices709 edges709 [17, 289, 305, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code710 adj710 witness710 scaled710 6 vertices710 edges710 [17, 289, 306, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code711 adj711 witness711 scaled711 2 vertices711 edges711 [17, 289, 306, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code712 adj712 witness712 scaled712 2 vertices712 edges712 [17, 289, 307, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code713 adj713 witness713 scaled713 2 vertices713 edges713 [17, 290, 306, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code714 adj714 witness714 scaled714 2 vertices714 edges714 [18, 288, 304, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code715 adj715 witness715 scaled715 6 vertices715 edges715 [18, 288, 304, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code716 adj716 witness716 scaled716 2 vertices716 edges716 [18, 288, 304, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code717 adj717 witness717 scaled717 2 vertices717 edges717 [18, 288, 305, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code718 adj718 witness718 scaled718 2 vertices718 edges718 [18, 288, 305, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code719 adj719 witness719 scaled719 2 vertices719 edges719 [18, 288, 306, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At708N12Extra
