/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At234N16
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify the strict native score inequalities for a consecutive block of core-order 3 keys. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.ScoreListAssembly

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Orbit3At234N16

private def code234 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 2, 2, 3].get⟩

private def adj234 : Vector (List (Fin 10)) 10 := #v[[2], [3, 5, 7], [0, 4, 6, 9], [1, 4], [2, 3], [1, 6], [2, 5], [1, 8], [7, 9], [2, 8]]

private def witness234 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled234 : Vector Nat 10 := #v[0, 16, 32, 7, 9, 7, 9, 8, 8, 12]

private def vertices234 : Vector code234.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code234.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code234.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code234.extra 3))⟩]

private def edges234 : List (code234.Vertex × code234.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code234.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code234.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code234.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code234.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code234.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code234.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code234.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code234.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code234.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code234.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code234.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code234.extra 3))⟩, Sum.inl 2)]

private def code235 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 1, 5].get⟩

private def adj235 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2, 4, 9], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8]]

private def witness235 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled235 : Vector Nat 10 := #v[0, 16, 19, 39, 0, 13, 7, 6, 11, 17]

private def vertices235 : Vector code235.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code235.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code235.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code235.extra 3))⟩]

private def edges235 : List (code235.Vertex × code235.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code235.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code235.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code235.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code235.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code235.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code235.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code235.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code235.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code235.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code235.extra 3))⟩, Sum.inl 2)]

private def code236 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 2, 4].get⟩

private def adj236 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 5, 9], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [3, 8]]

private def witness236 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (3, 1), (4, 3), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled236 : Vector Nat 10 := #v[0, 48, 68, 128, 8, 14, 30, 14, 20, 42]

private def vertices236 : Vector code236.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code236.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code236.extra 3))⟩]

private def edges236 : List (code236.Vertex × code236.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code236.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code236.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code236.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code236.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code236.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code236.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code236.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code236.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code236.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code236.extra 3))⟩, Sum.inl 2)]

private def code237 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 3, 3].get⟩

private def adj237 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 7], [1, 2, 6, 9], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [3, 8]]

private def witness237 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled237 : Vector Nat 10 := #v[0, 16, 23, 43, 5, 2, 9, 5, 2, 9]

private def vertices237 : Vector code237.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code237.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code237.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code237.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code237.extra 3))⟩]

private def edges237 : List (code237.Vertex × code237.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code237.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code237.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code237.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code237.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code237.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code237.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code237.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code237.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code237.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code237.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code237.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code237.extra 3))⟩, Sum.inl 2)]

private def code238 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 1, 4].get⟩

private def adj238 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 4, 5, 9], [2, 3], [2, 3], [2, 7], [6, 8], [7, 9], [3, 8]]

private def witness238 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled238 : Vector Nat 10 := #v[0, 16, 15, 39, 7, 7, 8, 6, 10, 16]

private def vertices238 : Vector code238.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code238.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code238.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code238.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code238.extra 3))⟩]

private def edges238 : List (code238.Vertex × code238.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code238.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code238.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code238.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code238.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code238.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code238.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code238.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code238.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code238.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code238.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code238.extra 3))⟩, Sum.inl 2)]

private def code239 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 2, 3].get⟩

private def adj239 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 7], [1, 4, 6, 9], [2, 3], [2, 6], [3, 5], [2, 8], [7, 9], [3, 8]]

private def witness239 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled239 : Vector Nat 10 := #v[0, 16, 14, 40, 10, 4, 8, 6, 6, 12]

private def vertices239 : Vector code239.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code239.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code239.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code239.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code239.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code239.extra 3))⟩]

private def edges239 : List (code239.Vertex × code239.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code239.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code239.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code239.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code239.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code239.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code239.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code239.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code239.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code239.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code239.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code239.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code239.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code239.extra 3))⟩, Sum.inl 2)]

private def code240 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 2, 2, 2].get⟩

private def adj240 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 8], [1, 5, 7, 9], [2, 5], [3, 4], [2, 7], [3, 6], [2, 9], [3, 8]]

private def witness240 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 3), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (4, 3), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 3), (4, 3), (0, 1), (3, 3), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 3), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled240 : Vector Nat 10 := #v[0, 48, 36, 120, 18, 30, 18, 30, 18, 30]

private def vertices240 : Vector code240.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code240.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code240.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code240.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code240.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code240.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code240.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code240.extra 3))⟩]

private def edges240 : List (code240.Vertex × code240.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code240.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code240.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code240.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code240.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code240.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code240.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code240.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code240.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code240.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code240.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code240.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code240.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code240.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code240.extra 3))⟩, Sum.inl 2)]

private def code241 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 1, 4].get⟩

private def adj241 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 4], [2, 3, 5, 9], [2, 4], [2, 7], [6, 8], [7, 9], [4, 8]]

private def witness241 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled241 : Vector Nat 10 := #v[0, 16, 17, 28, 44, 0, 9, 4, 7, 15]

private def vertices241 : Vector code241.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code241.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code241.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code241.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code241.extra 3))⟩]

private def edges241 : List (code241.Vertex × code241.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code241.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code241.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code241.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code241.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code241.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code241.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code241.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code241.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code241.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code241.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code241.extra 3))⟩, Sum.inl 2)]

private def code242 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 2, 3].get⟩

private def adj242 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 6, 9], [2, 6], [4, 5], [2, 8], [7, 9], [4, 8]]

private def witness242 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled242 : Vector Nat 10 := #v[0, 16, 19, 28, 46, 2, 5, 4, 2, 10]

private def vertices242 : Vector code242.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code242.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code242.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code242.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code242.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code242.extra 3))⟩]

private def edges242 : List (code242.Vertex × code242.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code242.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code242.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code242.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code242.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code242.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code242.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code242.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code242.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code242.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code242.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code242.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code242.extra 3))⟩, Sum.inl 2)]

private def code243 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 1, 3].get⟩

private def adj243 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5, 6, 7], [1, 4], [3, 5, 6, 9], [2, 4], [2, 4], [2, 8], [7, 9], [4, 8]]

private def witness243 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (6, 3), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 3), (5, 3), (1, 1), (4, 3), (3, 3), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 3), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled243 : Vector Nat 10 := #v[0, 48, 37, 84, 133, 22, 22, 14, 16, 38]

private def vertices243 : Vector code243.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code243.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code243.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code243.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code243.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code243.extra 3))⟩]

private def edges243 : List (code243.Vertex × code243.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code243.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code243.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code243.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code243.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code243.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code243.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code243.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code243.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code243.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code243.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code243.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code243.extra 3))⟩, Sum.inl 2)]

private def code244 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 2, 2].get⟩

private def adj244 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5, 6, 8], [1, 4], [3, 5, 7, 9], [2, 4], [2, 7], [4, 6], [2, 9], [4, 8]]

private def witness244 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled244 : Vector Nat 10 := #v[0, 16, 8, 28, 44, 8, 3, 9, 3, 9]

private def vertices244 : Vector code244.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code244.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code244.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code244.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code244.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code244.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code244.extra 3))⟩]

private def edges244 : List (code244.Vertex × code244.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code244.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code244.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code244.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code244.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code244.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code244.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code244.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code244.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code244.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code244.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code244.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code244.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code244.extra 3))⟩, Sum.inl 2)]

private def code245 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 0, 1, 3].get⟩

private def adj245 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 7], [1, 5], [2, 5, 6, 9], [3, 4], [2, 4], [2, 8], [7, 9], [4, 8]]

private def witness245 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled245 : Vector Nat 10 := #v[0, 16, 13, 28, 45, 36, 0, 3, 2, 11]

private def vertices245 : Vector code245.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code245.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code245.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code245.extra 3))⟩]

private def edges245 : List (code245.Vertex × code245.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code245.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code245.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code245.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code245.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code245.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code245.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code245.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code245.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code245.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code245.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code245.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code245.extra 3))⟩, Sum.inl 2)]

private def code246 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 0, 2, 2].get⟩

private def adj246 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 5, 7, 9], [3, 4], [2, 7], [4, 6], [2, 9], [4, 8]]

private def witness246 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (3, 3)], #v[(5, 1), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (2, 1), (3, 3), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (3, 3), (2, 1), (1, 1), (0, 1)]]

private def scaled246 : Vector Nat 10 := #v[0, 48, 44, 84, 140, 108, 5, 17, 5, 17]

private def vertices246 : Vector code246.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code246.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code246.extra 3))⟩]

private def edges246 : List (code246.Vertex × code246.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code246.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code246.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code246.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code246.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code246.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code246.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code246.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code246.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code246.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code246.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code246.extra 3))⟩, Sum.inl 2)]

private def code247 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 1, 1, 2].get⟩

private def adj247 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5, 7, 8], [1, 6], [5, 6, 7, 9], [2, 4], [3, 4], [2, 4], [2, 9], [4, 8]]

private def witness247 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (4, 1), (5, 1), (3, 1), (5, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled247 : Vector Nat 10 := #v[0, 16, 5, 28, 45, 5, 36, 5, 2, 10]

private def vertices247 : Vector code247.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code247.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code247.extra 3))⟩]

private def edges247 : List (code247.Vertex × code247.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code247.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code247.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code247.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code247.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code247.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code247.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code247.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code247.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code247.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code247.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code247.extra 3))⟩, Sum.inl 2)]

private def code248 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 0, 1, 2].get⟩

private def adj248 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 6, 7, 9], [3, 7], [2, 4], [4, 5], [2, 9], [4, 8]]

private def witness248 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (2, 2), (4, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled248 : Vector Nat 10 := #v[0, 16, 8, 28, 43, 36, 0, 40, 1, 6]

private def vertices248 : Vector code248.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code248.extra 3))⟩]

private def edges248 : List (code248.Vertex × code248.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code248.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code248.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code248.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code248.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code248.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code248.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code248.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code248.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code248.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code248.extra 3))⟩, Sum.inl 2)]

private def code249 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 1, 1, 1].get⟩

private def adj249 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 8, 9], [2, 4], [3, 8], [2, 4], [4, 6], [2, 4]]

private def witness249 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (7, 3), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 3), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (5, 1)], #v[(7, 3), (6, 3), (0, 1), (5, 3), (2, 3), (1, 1), (4, 3), (1, 1), (3, 3), (1, 1)], #v[(2, 1), (1, 1), (5, 3), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 3), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (2, 2)], #v[(3, 1), (2, 1), (4, 3), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(4, 1), (3, 1), (3, 3), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled249 : Vector Nat 10 := #v[0, 48, 9, 84, 129, 12, 108, 12, 120, 12]

private def vertices249 : Vector code249.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code249.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code249.extra 3))⟩]

private def edges249 : List (code249.Vertex × code249.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code249.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code249.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code249.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code249.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code249.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code249.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code249.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code249.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code249.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code249.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code249.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[32, 290, 290, 291],
  [33, 288, 289, 293],
  [33, 288, 290, 292],
  [33, 288, 291, 291],
  [33, 289, 289, 292],
  [33, 289, 290, 291],
  [33, 290, 290, 290],
  [34, 288, 289, 292],
  [34, 288, 290, 291],
  [34, 289, 289, 291],
  [34, 289, 290, 290],
  [35, 288, 289, 291],
  [35, 288, 290, 290],
  [35, 289, 289, 290],
  [36, 288, 289, 290],
  [36, 289, 289, 289]]

macro "mostafaReplayOrbit3At234N16" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code234 adj234 witness234 scaled234 2 vertices234 edges234 [32, 290, 290, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code235 adj235 witness235 scaled235 2 vertices235 edges235 [33, 288, 289, 293]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code236 adj236 witness236 scaled236 6 vertices236 edges236 [33, 288, 290, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code237 adj237 witness237 scaled237 2 vertices237 edges237 [33, 288, 291, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code238 adj238 witness238 scaled238 2 vertices238 edges238 [33, 289, 289, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code239 adj239 witness239 scaled239 2 vertices239 edges239 [33, 289, 290, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code240 adj240 witness240 scaled240 6 vertices240 edges240 [33, 290, 290, 290]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code241 adj241 witness241 scaled241 2 vertices241 edges241 [34, 288, 289, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code242 adj242 witness242 scaled242 2 vertices242 edges242 [34, 288, 290, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code243 adj243 witness243 scaled243 6 vertices243 edges243 [34, 289, 289, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code244 adj244 witness244 scaled244 2 vertices244 edges244 [34, 289, 290, 290]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code245 adj245 witness245 scaled245 2 vertices245 edges245 [35, 288, 289, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code246 adj246 witness246 scaled246 6 vertices246 edges246 [35, 288, 290, 290]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code247 adj247 witness247 scaled247 2 vertices247 edges247 [35, 289, 289, 290]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code248 adj248 witness248 scaled248 2 vertices248 edges248 [36, 288, 289, 290]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code249 adj249 witness249 scaled249 6 vertices249 edges249 [36, 289, 289, 289]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At234N16
