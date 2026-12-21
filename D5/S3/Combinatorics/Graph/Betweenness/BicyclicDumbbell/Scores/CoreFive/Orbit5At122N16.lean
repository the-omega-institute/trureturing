/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At122N16
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify the strict native score inequalities for a consecutive block of core-order 5 keys. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.ScoreListAssembly

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
set_option maxRecDepth 40000
set_option maxHeartbeats 0
namespace Orbit5At122N16

private def code122 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 1, 1, 2].get⟩

private def adj122 : Vector (List (Fin 10)) 10 := #v[[4], [4], [5, 6, 7], [5, 6, 8], [0, 1, 7, 9], [2, 3], [2, 3], [2, 4], [3, 9], [4, 8]]

private def witness122 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (3, 1), (4, 1), (1, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (1, 1), (3, 2), (3, 1)], #v[(4, 1), (4, 1), (2, 2), (0, 1), (3, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1)], #v[(1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (4, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 2), (0, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled122 : Vector Nat 10 := #v[0, 0, 19, 11, 36, 3, 3, 20, 12, 14]

private def vertices122 : Vector code122.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code122.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code122.extra 5))⟩]

private def edges122 : List (code122.Vertex × code122.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code122.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code122.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code122.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code122.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code122.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code122.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code122.extra 5))⟩, Sum.inl 4)]

private def code123 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 2, 0, 2].get⟩

private def adj123 : Vector (List (Fin 10)) 10 := #v[[4], [4], [4, 5, 6], [5, 7, 8], [0, 1, 2, 9], [2, 3], [2, 7], [3, 6], [3, 9], [4, 8]]

private def witness123 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (4, 2), (1, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (4, 2), (1, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (4, 2), (2, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(1, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1)], #v[(3, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled123 : Vector Nat 10 := #v[0, 0, 26, 12, 36, 6, 8, 4, 8, 10]

private def vertices123 : Vector code123.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code123.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code123.extra 5))⟩]

private def edges123 : List (code123.Vertex × code123.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code123.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code123.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code123.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code123.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code123.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code123.extra 5))⟩, Sum.inl 4)]

private def code124 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 2, 1, 1].get⟩

private def adj124 : Vector (List (Fin 10)) 10 := #v[[4], [4], [5, 6, 8], [5, 7, 9], [0, 1, 8, 9], [2, 3], [2, 7], [3, 6], [2, 4], [3, 4]]

private def witness124 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (4, 1), (2, 1), (2, 1)], #v[(2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (4, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (1, 1)], #v[(1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (3, 1), (1, 1), (1, 1)], #v[(4, 2), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (2, 1)], #v[(2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled124 : Vector Nat 10 := #v[0, 0, 18, 18, 34, 4, 4, 4, 16, 16]

private def vertices124 : Vector code124.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code124.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code124.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code124.extra 5))⟩]

private def edges124 : List (code124.Vertex × code124.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code124.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code124.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code124.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code124.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code124.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code124.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code124.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code124.extra 5))⟩, Sum.inl 4)]

private def code125 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 3, 0, 1].get⟩

private def adj125 : Vector (List (Fin 10)) 10 := #v[[4], [4], [4, 5, 6], [5, 8, 9], [0, 1, 2, 9], [2, 3], [2, 7], [6, 8], [3, 7], [3, 4]]

private def witness125 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(1, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled125 : Vector Nat 10 := #v[0, 0, 24, 16, 34, 4, 10, 4, 6, 12]

private def vertices125 : Vector code125.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code125.extra 5))⟩]

private def edges125 : List (code125.Vertex × code125.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code125.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code125.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code125.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code125.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code125.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code125.extra 5))⟩, Sum.inl 4)]

private def code126 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 4, 0, 0].get⟩

private def adj126 : Vector (List (Fin 10)) 10 := #v[[4], [4], [4, 5, 6], [4, 5, 9], [0, 1, 2, 3], [2, 3], [2, 7], [6, 8], [7, 9], [3, 8]]

private def witness126 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 2), (3, 2), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled126 : Vector Nat 10 := #v[0, 0, 21, 21, 33, 3, 12, 6, 6, 12]

private def vertices126 : Vector code126.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code126.extra 3))⟩]

private def edges126 : List (code126.Vertex × code126.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code126.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code126.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code126.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

private def code127 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 2, 2, 0, 1].get⟩

private def adj127 : Vector (List (Fin 10)) 10 := #v[[4], [4], [4, 5, 7], [6, 8, 9], [0, 1, 2, 9], [2, 6], [3, 5], [2, 8], [3, 7], [3, 4]]

private def witness127 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 2), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 2), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (3, 3), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (3, 3), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(1, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 2), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 2)], #v[(4, 2), (4, 2), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 2)], #v[(4, 2), (4, 2), (2, 1), (1, 1), (3, 2), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled127 : Vector Nat 10 := #v[0, 0, 72, 48, 104, 20, 14, 20, 14, 38]

private def vertices127 : Vector code127.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code127.extra 5))⟩]

private def edges127 : List (code127.Vertex × code127.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code127.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code127.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code127.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code127.extra 5))⟩, Sum.inl 4)]

private def code128 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 2, 3, 0, 0].get⟩

private def adj128 : Vector (List (Fin 10)) 10 := #v[[4], [4], [4, 5, 7], [4, 6, 9], [0, 1, 2, 3], [2, 6], [3, 5], [2, 8], [7, 9], [3, 8]]

private def witness128 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (4, 2), (2, 1), (2, 1), (3, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled128 : Vector Nat 10 := #v[0, 0, 22, 22, 34, 4, 4, 8, 4, 8]

private def vertices128 : Vector code128.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code128.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code128.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code128.extra 3))⟩]

private def edges128 : List (code128.Vertex × code128.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code128.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code128.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code128.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code128.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code128.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code128.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code128.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

private def code129 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 0, 2, 0, 2].get⟩

private def adj129 : Vector (List (Fin 10)) 10 := #v[[5], [3], [4, 5, 6], [1, 5], [2, 7, 8], [0, 2, 3, 9], [2, 7], [4, 6], [4, 9], [5, 8]]

private def witness129 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1)], #v[(4, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled129 : Vector Nat 10 := #v[0, 0, 28, 16, 13, 44, 5, 2, 4, 8]

private def vertices129 : Vector code129.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code129.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code129.extra 5))⟩]

private def edges129 : List (code129.Vertex × code129.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code129.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code129.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code129.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code129.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code129.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code129.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code129.extra 5))⟩, Sum.inl 4)]

private def code130 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 0, 2, 1, 1].get⟩

private def adj130 : Vector (List (Fin 10)) 10 := #v[[5], [3], [4, 6, 8], [1, 5], [2, 7, 9], [0, 3, 8, 9], [2, 7], [4, 6], [2, 5], [4, 5]]

private def witness130 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (2, 1)], #v[(3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (1, 1)], #v[(4, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1)]]

private def scaled130 : Vector Nat 10 := #v[0, 0, 16, 16, 16, 42, 2, 2, 16, 16]

private def vertices130 : Vector code130.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code130.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code130.extra 5))⟩]

private def edges130 : List (code130.Vertex × code130.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code130.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code130.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code130.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code130.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code130.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code130.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code130.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code130.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code130.extra 5))⟩, Sum.inl 4)]

private def code131 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 0, 3, 0, 1].get⟩

private def adj131 : Vector (List (Fin 10)) 10 := #v[[5], [3], [4, 5, 6], [1, 5], [2, 8, 9], [0, 2, 3, 9], [2, 7], [6, 8], [4, 7], [4, 5]]

private def witness131 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 1), (4, 2), (2, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (4, 1), (5, 1), (5, 2), (3, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (3, 1), (4, 1), (4, 2), (2, 1)], #v[(3, 2), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 2), (1, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 2), (5, 2), (2, 1), (4, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(2, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled131 : Vector Nat 10 := #v[0, 0, 28, 16, 16, 42, 10, 2, 4, 8]

private def vertices131 : Vector code131.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code131.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code131.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code131.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code131.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code131.extra 5))⟩]

private def edges131 : List (code131.Vertex × code131.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code131.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code131.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code131.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code131.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code131.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code131.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code131.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code131.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code131.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code131.extra 5))⟩, Sum.inl 4)]

private def code132 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 0, 4, 0, 0].get⟩

private def adj132 : Vector (List (Fin 10)) 10 := #v[[5], [3], [4, 5, 6], [1, 5], [2, 5, 9], [0, 2, 3, 4], [2, 7], [6, 8], [7, 9], [4, 8]]

private def witness132 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 2), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled132 : Vector Nat 10 := #v[0, 0, 20, 16, 20, 40, 12, 4, 4, 12]

private def vertices132 : Vector code132.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code132.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code132.extra 3))⟩]

private def edges132 : List (code132.Vertex × code132.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code132.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code132.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code132.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code132.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code132.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code132.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code132.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

private def code133 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 1, 1, 0, 2].get⟩

private def adj133 : Vector (List (Fin 10)) 10 := #v[[5], [3], [5, 6, 7], [1, 5], [6, 7, 8], [0, 2, 3, 9], [2, 4], [2, 4], [4, 9], [5, 8]]

private def witness133 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (4, 3), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (5, 3), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (3, 3), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 3), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 3), (5, 3), (2, 2), (4, 3), (0, 1), (3, 3), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 2)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (2, 1), (3, 2)], #v[(3, 1), (4, 1), (3, 3), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2), (1, 1), (0, 1)]]

private def scaled133 : Vector Nat 10 := #v[0, 0, 73, 48, 25, 134, 13, 13, 20, 34]

private def vertices133 : Vector code133.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code133.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code133.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code133.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code133.extra 5))⟩]

private def edges133 : List (code133.Vertex × code133.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code133.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code133.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code133.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code133.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code133.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code133.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code133.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code133.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code133.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code133.extra 5))⟩, Sum.inl 4)]

private def code134 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 1, 1, 1, 1].get⟩

private def adj134 : Vector (List (Fin 10)) 10 := #v[[5], [3], [6, 7, 8], [1, 5], [6, 7, 9], [0, 3, 8, 9], [2, 4], [2, 4], [2, 5], [4, 5]]

private def witness134 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (4, 2), (2, 1), (2, 1)], #v[(3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 2), (5, 2), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (1, 1), (3, 3)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 2), (4, 2), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 3), (1, 1)], #v[(1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (3, 2), (1, 1), (1, 1)], #v[(4, 2), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 2), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (2, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (3, 3), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1)], #v[(2, 1), (3, 1), (3, 3), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled134 : Vector Nat 10 := #v[0, 0, 43, 48, 43, 130, 7, 7, 50, 50]

private def vertices134 : Vector code134.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code134.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code134.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code134.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code134.extra 5))⟩]

private def edges134 : List (code134.Vertex × code134.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code134.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code134.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code134.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code134.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code134.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code134.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code134.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code134.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code134.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code134.extra 5))⟩, Sum.inl 4)]

private def code135 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 1, 2, 0, 1].get⟩

private def adj135 : Vector (List (Fin 10)) 10 := #v[[5], [3], [5, 6, 7], [1, 5], [6, 8, 9], [0, 2, 3, 9], [2, 4], [2, 8], [4, 7], [4, 5]]

private def witness135 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2)], #v[(4, 2), (5, 2), (2, 1), (4, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled135 : Vector Nat 10 := #v[0, 0, 23, 16, 11, 43, 2, 6, 3, 12]

private def vertices135 : Vector code135.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code135.extra 5))⟩]

private def edges135 : List (code135.Vertex × code135.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code135.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code135.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code135.extra 5))⟩, Sum.inl 4)]

private def code136 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 1, 3, 0, 0].get⟩

private def adj136 : Vector (List (Fin 10)) 10 := #v[[5], [3], [5, 6, 7], [1, 5], [5, 6, 9], [0, 2, 3, 4], [2, 4], [2, 8], [7, 9], [4, 8]]

private def witness136 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 2), (4, 2), (1, 1), (3, 2), (1, 1), (2, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (3, 3), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (5, 2), (2, 1), (4, 2), (2, 1), (3, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (3, 3), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled136 : Vector Nat 10 := #v[0, 0, 61, 48, 61, 127, 7, 23, 10, 23]

private def vertices136 : Vector code136.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code136.extra 3))⟩]

private def edges136 : List (code136.Vertex × code136.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code136.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

private def code137 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 1, 2, 2, 0, 0].get⟩

private def adj137 : Vector (List (Fin 10)) 10 := #v[[5], [3], [5, 6, 8], [1, 5], [5, 7, 9], [0, 2, 3, 4], [2, 7], [4, 6], [2, 9], [4, 8]]

private def witness137 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled137 : Vector Nat 10 := #v[0, 0, 20, 16, 20, 42, 3, 3, 3, 3]

private def vertices137 : Vector code137.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code137.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code137.extra 3))⟩]

private def edges137 : List (code137.Vertex × code137.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code137.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code137.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code137.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code137.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

def keys : List (List ℕ) := [[64, 320, 561, 561, 577, 834],
  [64, 320, 561, 562, 576, 834],
  [64, 320, 561, 562, 577, 833],
  [64, 320, 561, 563, 576, 833],
  [64, 320, 561, 564, 576, 832],
  [64, 320, 562, 562, 576, 833],
  [64, 320, 562, 563, 576, 832],
  [64, 321, 560, 562, 576, 834],
  [64, 321, 560, 562, 577, 833],
  [64, 321, 560, 563, 576, 833],
  [64, 321, 560, 564, 576, 832],
  [64, 321, 561, 561, 576, 834],
  [64, 321, 561, 561, 577, 833],
  [64, 321, 561, 562, 576, 833],
  [64, 321, 561, 563, 576, 832],
  [64, 321, 562, 562, 576, 832]]

macro "mostafaReplayOrbit5At122N16" : term =>
  `(show MostafaFinal.ScoresOn 5 keys from
      MostafaFourCore.scoresOn_cons_of_compact code122 adj122 witness122 scaled122 2 vertices122 edges122 [64, 320, 561, 561, 577, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code123 adj123 witness123 scaled123 2 vertices123 edges123 [64, 320, 561, 562, 576, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code124 adj124 witness124 scaled124 2 vertices124 edges124 [64, 320, 561, 562, 577, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code125 adj125 witness125 scaled125 2 vertices125 edges125 [64, 320, 561, 563, 576, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code126 adj126 witness126 scaled126 2 vertices126 edges126 [64, 320, 561, 564, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code127 adj127 witness127 scaled127 6 vertices127 edges127 [64, 320, 562, 562, 576, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code128 adj128 witness128 scaled128 2 vertices128 edges128 [64, 320, 562, 563, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code129 adj129 witness129 scaled129 2 vertices129 edges129 [64, 321, 560, 562, 576, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code130 adj130 witness130 scaled130 2 vertices130 edges130 [64, 321, 560, 562, 577, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code131 adj131 witness131 scaled131 2 vertices131 edges131 [64, 321, 560, 563, 576, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code132 adj132 witness132 scaled132 2 vertices132 edges132 [64, 321, 560, 564, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code133 adj133 witness133 scaled133 6 vertices133 edges133 [64, 321, 561, 561, 576, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code134 adj134 witness134 scaled134 6 vertices134 edges134 [64, 321, 561, 561, 577, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code135 adj135 witness135 scaled135 2 vertices135 edges135 [64, 321, 561, 562, 576, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code136 adj136 witness136 scaled136 6 vertices136 edges136 [64, 321, 561, 563, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code137 adj137 witness137 scaled137 2 vertices137 edges137 [64, 321, 562, 562, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 5))

end Orbit5At122N16
