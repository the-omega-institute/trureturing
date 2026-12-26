/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At816N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 816 through 827. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At816N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code816 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 2, 2].get⟩

private def adj816 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 9], [2, 8, 10], [2, 3], [4, 8], [5, 7], [4, 10], [5, 9]]

private def witness816 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled816 : Vector Nat 11 := #v[0, 18, 50, 32, 24, 24, 42, 3, 3, 3, 3]

private def vertices816 : Vector code816.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code816.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code816.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code816.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code816.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code816.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code816.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code816.extra 4))⟩]

private def edges816 : List (code816.Vertex × code816.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code816.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code816.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code816.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code816.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code816.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code816.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code816.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code816.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code816.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code816.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code816.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code816.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code816.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code816.extra 4))⟩, Sum.inl 3)]

private def code817 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 0, 3].get⟩

private def adj817 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 7, 10], [2, 3], [2, 5], [4, 9], [8, 10], [5, 9]]

private def witness817 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (3, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled817 : Vector Nat 11 := #v[0, 18, 50, 32, 34, 18, 42, 10, 12, 2, 4]

private def vertices817 : Vector code817.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code817.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code817.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code817.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code817.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code817.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code817.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code817.extra 4))⟩]

private def edges817 : List (code817.Vertex × code817.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code817.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code817.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code817.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code817.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code817.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code817.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code817.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code817.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code817.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code817.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code817.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code817.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code817.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code817.extra 4))⟩, Sum.inl 3)]

private def code818 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 1, 2].get⟩

private def adj818 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [7, 8, 10], [2, 3], [2, 5], [4, 5], [4, 10], [5, 9]]

private def witness818 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled818 : Vector Nat 11 := #v[0, 18, 51, 32, 28, 12, 42, 15, 2, 7, 3]

private def vertices818 : Vector code818.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code818.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code818.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code818.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code818.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code818.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code818.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code818.extra 4))⟩]

private def edges818 : List (code818.Vertex × code818.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code818.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code818.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code818.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code818.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code818.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code818.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code818.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code818.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code818.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code818.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code818.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code818.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code818.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code818.extra 4))⟩, Sum.inl 3)]

private def code819 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 0, 2].get⟩

private def adj819 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 8, 10], [2, 3], [2, 8], [5, 7], [4, 10], [5, 9]]

private def witness819 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 2), (3, 1), (3, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled819 : Vector Nat 11 := #v[0, 18, 52, 32, 34, 14, 42, 10, 4, 6, 2]

private def vertices819 : Vector code819.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code819.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code819.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code819.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code819.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code819.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code819.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code819.extra 4))⟩]

private def edges819 : List (code819.Vertex × code819.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code819.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code819.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code819.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code819.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code819.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code819.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code819.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code819.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code819.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code819.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code819.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code819.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code819.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code819.extra 4))⟩, Sum.inl 3)]

private def code820 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 1, 1].get⟩

private def adj820 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 10], [8, 9, 10], [2, 3], [2, 8], [5, 7], [4, 5], [4, 5]]

private def witness820 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 3), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 3), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 3), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 3), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (2, 1), (3, 3), (1, 1), (1, 1)], #v[(7, 3), (6, 3), (3, 3), (5, 3), (2, 2), (0, 1), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 3), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 3), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 2), (0, 1)]]

private def scaled820 : Vector Nat 11 := #v[0, 54, 158, 96, 89, 25, 126, 42, 22, 15, 15]

private def vertices820 : Vector code820.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code820.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code820.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code820.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code820.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code820.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code820.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code820.extra 4))⟩]

private def edges820 : List (code820.Vertex × code820.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code820.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code820.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code820.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code820.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code820.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code820.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code820.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code820.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code820.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code820.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code820.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code820.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code820.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code820.extra 4))⟩, Sum.inl 3)]

private def code821 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 0, 1].get⟩

private def adj821 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 10], [4, 9, 10], [2, 3], [2, 8], [7, 9], [5, 8], [4, 5]]

private def witness821 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled821 : Vector Nat 11 := #v[0, 18, 54, 32, 28, 12, 42, 16, 8, 6, 0]

private def vertices821 : Vector code821.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code821.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code821.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code821.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code821.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code821.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code821.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code821.extra 4))⟩]

private def edges821 : List (code821.Vertex × code821.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code821.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code821.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code821.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code821.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code821.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code821.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code821.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code821.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code821.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code821.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code821.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code821.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code821.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code821.extra 4))⟩, Sum.inl 3)]

private def code822 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 0, 2].get⟩

private def adj822 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 8, 10], [2, 3], [2, 6], [4, 10], [6, 9]]

private def witness822 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 2), (4, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 2), (3, 2), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled822 : Vector Nat 11 := #v[0, 18, 50, 32, 18, 20, 18, 42, 20, 2, 2]

private def vertices822 : Vector code822.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code822.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code822.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code822.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code822.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code822.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code822.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code822.extra 4))⟩]

private def edges822 : List (code822.Vertex × code822.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code822.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code822.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code822.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code822.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code822.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code822.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code822.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code822.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code822.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code822.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code822.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code822.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code822.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code822.extra 4))⟩, Sum.inl 3)]

private def code823 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 1, 1].get⟩

private def adj823 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 10], [2, 4], [8, 9, 10], [2, 3], [2, 6], [4, 6], [4, 6]]

private def witness823 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 2), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 2), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 3), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 3), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (3, 3), (0, 1), (3, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 3), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (2, 2), (0, 1)]]

private def scaled823 : Vector Nat 11 := #v[0, 54, 154, 96, 49, 62, 49, 126, 62, 7, 7]

private def vertices823 : Vector code823.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code823.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code823.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code823.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code823.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code823.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code823.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code823.extra 4))⟩]

private def edges823 : List (code823.Vertex × code823.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code823.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code823.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code823.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code823.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code823.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code823.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code823.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code823.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code823.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code823.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code823.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code823.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code823.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code823.extra 4))⟩, Sum.inl 3)]

private def code824 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 2, 0, 1].get⟩

private def adj824 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 10], [2, 4], [4, 9, 10], [2, 3], [2, 9], [6, 8], [4, 6]]

private def witness824 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled824 : Vector Nat 11 := #v[0, 18, 52, 32, 20, 26, 8, 42, 16, 10, 0]

private def vertices824 : Vector code824.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code824.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code824.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code824.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code824.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code824.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code824.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code824.extra 4))⟩]

private def edges824 : List (code824.Vertex × code824.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code824.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code824.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code824.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code824.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code824.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code824.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code824.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code824.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code824.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code824.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code824.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code824.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code824.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code824.extra 4))⟩, Sum.inl 3)]

private def code825 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 0, 3].get⟩

private def adj825 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 5, 8], [2, 4, 10], [3, 7], [2, 6], [4, 9], [8, 10], [5, 9]]

private def witness825 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (2, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled825 : Vector Nat 11 := #v[0, 18, 50, 32, 20, 20, 42, 48, 8, 2, 8]

private def vertices825 : Vector code825.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code825.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code825.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code825.extra 4))⟩]

private def edges825 : List (code825.Vertex × code825.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code825.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code825.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code825.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code825.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code825.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code825.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code825.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code825.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code825.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code825.extra 4))⟩, Sum.inl 3)]

private def code826 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 1, 2].get⟩

private def adj826 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 9], [2, 8, 10], [3, 7], [2, 6], [4, 5], [4, 10], [5, 9]]

private def witness826 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 2), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 2), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (1, 1), (4, 2), (3, 2), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled826 : Vector Nat 11 := #v[0, 18, 51, 32, 20, 20, 42, 48, 1, 2, 2]

private def vertices826 : Vector code826.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code826.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code826.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code826.extra 4))⟩]

private def edges826 : List (code826.Vertex × code826.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code826.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code826.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code826.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code826.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code826.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code826.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code826.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code826.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code826.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code826.extra 4))⟩, Sum.inl 3)]

private def code827 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 0, 2].get⟩

private def adj827 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 5, 9], [4, 7, 10], [3, 8], [2, 5], [2, 6], [4, 10], [5, 9]]

private def witness827 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (3, 1), (6, 1), (4, 1), (7, 1), (8, 3)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (2, 1), (5, 1), (3, 1), (6, 1), (7, 3)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (1, 1), (4, 1), (2, 1), (5, 1), (6, 3)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (2, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (4, 2), (1, 1), (3, 2), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (1, 1), (4, 1), (5, 3)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 3), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (3, 1), (4, 3)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 3), (3, 1), (0, 1), (1, 1)], #v[(8, 3), (7, 3), (3, 3), (6, 3), (2, 2), (1, 1), (5, 3), (2, 1), (4, 3), (1, 1), (0, 1)]]

private def scaled827 : Vector Nat 11 := #v[0, 54, 155, 96, 85, 40, 126, 30, 144, 15, 5]

private def vertices827 : Vector code827.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code827.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code827.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code827.extra 4))⟩]

private def edges827 : List (code827.Vertex × code827.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code827.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code827.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code827.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code827.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code827.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code827.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code827.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code827.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code827.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code827.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice816" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 816 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 816).take 12 = [[19, 288, 304, 562, 562], [19, 288, 305, 560, 563], [19, 288, 305, 561, 562], [19, 288, 306, 560, 562], [19, 288, 306, 561, 561], [19, 288, 307, 560, 561], [19, 289, 305, 560, 562], [19, 289, 305, 561, 561], [19, 289, 306, 560, 561], [20, 288, 304, 560, 563], [20, 288, 304, 561, 562], [20, 288, 305, 560, 562]] from by decide +kernel) <|
        scoresOn_cons_of_compact code816 adj816 witness816 scaled816 2 vertices816 edges816 [19, 288, 304, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code817 adj817 witness817 scaled817 2 vertices817 edges817 [19, 288, 305, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code818 adj818 witness818 scaled818 2 vertices818 edges818 [19, 288, 305, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code819 adj819 witness819 scaled819 2 vertices819 edges819 [19, 288, 306, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code820 adj820 witness820 scaled820 6 vertices820 edges820 [19, 288, 306, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code821 adj821 witness821 scaled821 2 vertices821 edges821 [19, 288, 307, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code822 adj822 witness822 scaled822 2 vertices822 edges822 [19, 289, 305, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code823 adj823 witness823 scaled823 6 vertices823 edges823 [19, 289, 305, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code824 adj824 witness824 scaled824 2 vertices824 edges824 [19, 289, 306, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code825 adj825 witness825 scaled825 2 vertices825 edges825 [20, 288, 304, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code826 adj826 witness826 scaled826 2 vertices826 edges826 [20, 288, 304, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code827 adj827 witness827 scaled827 6 vertices827 edges827 [20, 288, 305, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At816N12Extra
