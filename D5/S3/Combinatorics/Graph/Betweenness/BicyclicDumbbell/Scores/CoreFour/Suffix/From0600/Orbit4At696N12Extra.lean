/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At696N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 696 through 707. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At696N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code696 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 0, 1].get⟩

private def adj696 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 8, 9], [2, 3], [1, 7], [6, 8], [4, 7], [2, 4]]

private def witness696 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled696 : Vector Nat 10 := #v[0, 25, 18, 18, 15, 18, 14, 14, 14, 0]

private def vertices696 : Vector code696.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code696.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code696.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code696.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code696.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code696.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code696.extra 4))⟩]

private def edges696 : List (code696.Vertex × code696.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code696.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code696.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code696.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code696.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code696.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code696.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code696.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code696.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code696.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code696.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code696.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code696.extra 4))⟩, Sum.inl 3)]

private def code697 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 0, 5].get⟩

private def adj697 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5], [2, 3, 9], [3, 6], [5, 7], [6, 8], [7, 9], [4, 8]]

private def witness697 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled697 : Vector Nat 10 := #v[0, 16, 28, 21, 21, 15, 9, 6, 9, 15]

private def vertices697 : Vector code697.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code697.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code697.extra 4))⟩]

private def edges697 : List (code697.Vertex × code697.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code697.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code697.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code697.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code697.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code697.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code697.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code697.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code697.extra 4))⟩, Sum.inl 3)]

private def code698 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 1, 4].get⟩

private def adj698 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6], [2, 5, 9], [3, 4], [3, 7], [6, 8], [7, 9], [4, 8]]

private def witness698 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled698 : Vector Nat 10 := #v[0, 16, 31, 21, 21, 3, 12, 6, 6, 12]

private def vertices698 : Vector code698.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code698.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code698.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code698.extra 4))⟩]

private def edges698 : List (code698.Vertex × code698.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code698.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code698.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code698.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code698.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code698.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code698.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code698.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code698.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code698.extra 4))⟩, Sum.inl 3)]

private def code699 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 2, 3].get⟩

private def adj699 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 6, 9], [3, 6], [4, 5], [3, 8], [7, 9], [4, 8]]

private def witness699 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled699 : Vector Nat 10 := #v[0, 16, 32, 22, 22, 4, 4, 8, 4, 8]

private def vertices699 : Vector code699.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code699.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code699.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code699.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code699.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code699.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code699.extra 4))⟩]

private def edges699 : List (code699.Vertex × code699.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code699.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code699.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code699.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code699.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code699.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code699.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code699.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code699.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code699.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code699.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code699.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code699.extra 4))⟩, Sum.inl 3)]

private def code700 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 0, 4].get⟩

private def adj700 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 5, 9], [2, 4], [3, 7], [6, 8], [7, 9], [4, 8]]

private def witness700 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (4, 3), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 3), (5, 3), (4, 3), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled700 : Vector Nat 10 := #v[0, 48, 92, 88, 64, 24, 40, 18, 14, 32]

private def vertices700 : Vector code700.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code700.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code700.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code700.extra 4))⟩]

private def edges700 : List (code700.Vertex × code700.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code700.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code700.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code700.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code700.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code700.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code700.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code700.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code700.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code700.extra 4))⟩, Sum.inl 3)]

private def code701 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 1, 3].get⟩

private def adj701 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [5, 6, 9], [2, 4], [3, 4], [3, 8], [7, 9], [4, 8]]

private def witness701 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled701 : Vector Nat 10 := #v[0, 16, 32, 24, 16, 12, 4, 10, 4, 6]

private def vertices701 : Vector code701.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code701.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code701.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code701.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code701.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code701.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code701.extra 4))⟩]

private def edges701 : List (code701.Vertex × code701.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code701.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code701.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code701.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code701.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code701.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code701.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code701.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code701.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code701.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code701.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code701.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code701.extra 4))⟩, Sum.inl 3)]

private def code702 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 2, 2].get⟩

private def adj702 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 7, 9], [2, 4], [3, 7], [4, 6], [3, 9], [4, 8]]

private def witness702 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 3), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 3), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled702 : Vector Nat 10 := #v[0, 48, 98, 72, 48, 38, 20, 14, 20, 14]

private def vertices702 : Vector code702.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code702.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code702.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code702.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code702.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code702.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code702.extra 4))⟩]

private def edges702 : List (code702.Vertex × code702.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code702.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code702.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code702.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code702.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code702.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code702.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code702.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code702.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code702.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code702.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code702.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code702.extra 4))⟩, Sum.inl 3)]

private def code703 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 0, 3].get⟩

private def adj703 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 6, 9], [2, 6], [4, 5], [3, 8], [7, 9], [4, 8]]

private def witness703 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled703 : Vector Nat 10 := #v[0, 16, 33, 31, 19, 6, 5, 9, 2, 5]

private def vertices703 : Vector code703.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code703.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code703.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code703.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code703.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code703.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code703.extra 4))⟩]

private def edges703 : List (code703.Vertex × code703.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code703.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code703.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code703.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code703.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code703.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code703.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code703.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code703.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code703.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code703.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code703.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code703.extra 4))⟩, Sum.inl 3)]

private def code704 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 1, 2].get⟩

private def adj704 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [6, 7, 9], [2, 6], [4, 5], [3, 4], [3, 9], [4, 8]]

private def witness704 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled704 : Vector Nat 10 := #v[0, 16, 34, 26, 12, 10, 8, 6, 8, 4]

private def vertices704 : Vector code704.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code704.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code704.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code704.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code704.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code704.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code704.extra 4))⟩]

private def edges704 : List (code704.Vertex × code704.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code704.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code704.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code704.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code704.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code704.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code704.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code704.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code704.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code704.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code704.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code704.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code704.extra 4))⟩, Sum.inl 3)]

private def code705 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 0, 2].get⟩

private def adj705 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 7, 9], [2, 6], [5, 7], [4, 6], [3, 9], [4, 8]]

private def witness705 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled705 : Vector Nat 10 := #v[0, 48, 108, 86, 56, 32, 20, 24, 14, 8]

private def vertices705 : Vector code705.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code705.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code705.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code705.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code705.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code705.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code705.extra 4))⟩]

private def edges705 : List (code705.Vertex × code705.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code705.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code705.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code705.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code705.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code705.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code705.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code705.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code705.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code705.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code705.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code705.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code705.extra 4))⟩, Sum.inl 3)]

private def code706 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 1, 1].get⟩

private def adj706 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [7, 8, 9], [2, 6], [5, 7], [4, 6], [3, 4], [3, 4]]

private def witness706 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled706 : Vector Nat 10 := #v[0, 16, 36, 23, 11, 14, 10, 8, 5, 5]

private def vertices706 : Vector code706.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code706.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code706.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code706.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code706.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code706.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code706.extra 4))⟩]

private def edges706 : List (code706.Vertex × code706.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code706.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code706.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code706.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code706.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code706.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code706.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code706.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code706.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code706.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code706.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code706.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code706.extra 4))⟩, Sum.inl 3)]

private def code707 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 0, 1].get⟩

private def adj707 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 8, 9], [2, 6], [5, 7], [6, 8], [4, 7], [3, 4]]

private def witness707 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled707 : Vector Nat 10 := #v[0, 16, 37, 23, 15, 15, 10, 7, 9, 0]

private def vertices707 : Vector code707.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code707.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code707.extra 4))⟩]

private def edges707 : List (code707.Vertex × code707.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code707.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code707.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code707.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code707.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code707.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code707.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code707.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code707.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code707.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice696" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 696 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 696).take 12 = [[16, 290, 307, 560, 561], [17, 288, 304, 560, 565], [17, 288, 304, 561, 564], [17, 288, 304, 562, 563], [17, 288, 305, 560, 564], [17, 288, 305, 561, 563], [17, 288, 305, 562, 562], [17, 288, 306, 560, 563], [17, 288, 306, 561, 562], [17, 288, 307, 560, 562], [17, 288, 307, 561, 561], [17, 288, 308, 560, 561]] from by decide +kernel) <|
        scoresOn_cons_of_compact code696 adj696 witness696 scaled696 2 vertices696 edges696 [16, 290, 307, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code697 adj697 witness697 scaled697 2 vertices697 edges697 [17, 288, 304, 560, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code698 adj698 witness698 scaled698 2 vertices698 edges698 [17, 288, 304, 561, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code699 adj699 witness699 scaled699 2 vertices699 edges699 [17, 288, 304, 562, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code700 adj700 witness700 scaled700 6 vertices700 edges700 [17, 288, 305, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code701 adj701 witness701 scaled701 2 vertices701 edges701 [17, 288, 305, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code702 adj702 witness702 scaled702 6 vertices702 edges702 [17, 288, 305, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code703 adj703 witness703 scaled703 2 vertices703 edges703 [17, 288, 306, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code704 adj704 witness704 scaled704 2 vertices704 edges704 [17, 288, 306, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code705 adj705 witness705 scaled705 6 vertices705 edges705 [17, 288, 307, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code706 adj706 witness706 scaled706 2 vertices706 edges706 [17, 288, 307, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code707 adj707 witness707 scaled707 2 vertices707 edges707 [17, 288, 308, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At696N12Extra
