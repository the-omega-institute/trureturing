/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At42N16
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
namespace Orbit5At42N16

private def code42 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 0, 2, 0, 3].get⟩

private def adj42 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 3, 5], [2, 4, 7], [1, 3, 6, 9], [2, 6], [4, 5], [3, 8], [7, 9], [4, 8]]

private def witness42 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled42 : Vector Nat 10 := #v[0, 0, 21, 29, 33, 4, 7, 7, 2, 7]

private def vertices42 : Vector code42.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code42.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code42.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code42.extra 5))⟩]

private def edges42 : List (code42.Vertex × code42.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code42.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code42.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code42.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code42.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code42.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code42.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code42.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code42.extra 5))⟩, Sum.inl 4)]

private def code43 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 0, 2, 1, 2].get⟩

private def adj43 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 3, 5], [2, 7, 8], [1, 6, 7, 9], [2, 6], [4, 5], [3, 4], [3, 9], [4, 8]]

private def witness43 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(5, 2), (0, 1), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(1, 1), (4, 2), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled43 : Vector Nat 10 := #v[0, 0, 22, 21, 28, 9, 11, 9, 6, 6]

private def vertices43 : Vector code43.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code43.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code43.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code43.extra 5))⟩]

private def edges43 : List (code43.Vertex × code43.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code43.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code43.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code43.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code43.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code43.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code43.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code43.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code43.extra 5))⟩, Sum.inl 4)]

private def code44 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 0, 3, 0, 2].get⟩

private def adj44 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 3, 5], [2, 4, 8], [1, 3, 7, 9], [2, 6], [5, 7], [4, 6], [3, 9], [4, 8]]

private def witness44 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(4, 2), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 2), (2, 1), (1, 1), (2, 2), (3, 1), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (2, 1), (3, 2), (2, 2), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled44 : Vector Nat 10 := #v[0, 0, 75, 83, 98, 23, 20, 33, 11, 11]

private def vertices44 : Vector code44.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code44.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code44.extra 5))⟩]

private def edges44 : List (code44.Vertex × code44.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code44.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code44.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code44.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code44.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code44.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code44.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code44.extra 5))⟩, Sum.inl 4)]

private def code45 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 0, 3, 1, 1].get⟩

private def adj45 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 3, 5], [2, 8, 9], [1, 7, 8, 9], [2, 6], [5, 7], [4, 6], [3, 4], [3, 4]]

private def witness45 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(5, 2), (0, 1), (4, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(1, 1), (4, 2), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (3, 2), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled45 : Vector Nat 10 := #v[0, 0, 24, 21, 27, 10, 10, 12, 7, 7]

private def vertices45 : Vector code45.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code45.extra 5))⟩]

private def edges45 : List (code45.Vertex × code45.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code45.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code45.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code45.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code45.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code45.extra 5))⟩, Sum.inl 4)]

private def code46 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 1, 0, 0, 4].get⟩

private def adj46 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 4, 5], [4, 5, 6], [1, 2, 3, 9], [2, 3], [3, 7], [6, 8], [7, 9], [4, 8]]

private def witness46 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(3, 2), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (3, 2), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(4, 2), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 3), (4, 2), (4, 3), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (3, 2), (2, 1), (4, 3), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled46 : Vector Nat 10 := #v[0, 0, 59, 66, 114, 16, 31, 14, 19, 41]

private def vertices46 : Vector code46.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code46.extra 5))⟩]

private def edges46 : List (code46.Vertex × code46.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code46.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code46.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code46.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code46.extra 5))⟩), (Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code46.extra 5))⟩, Sum.inl 4)]

private def code47 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 1, 0, 1, 3].get⟩

private def adj47 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 4, 5], [5, 6, 7], [1, 2, 6, 9], [2, 3], [3, 4], [3, 8], [7, 9], [4, 8]]

private def witness47 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 2), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled47 : Vector Nat 10 := #v[0, 0, 22, 15, 34, 8, 7, 6, 5, 11]

private def vertices47 : Vector code47.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code47.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code47.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code47.extra 5))⟩]

private def edges47 : List (code47.Vertex × code47.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code47.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code47.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code47.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code47.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code47.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code47.extra 5))⟩, Sum.inl 4)]

private def code48 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 1, 0, 2, 2].get⟩

private def adj48 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 4, 5], [5, 6, 8], [1, 2, 7, 9], [2, 3], [3, 7], [4, 6], [3, 9], [4, 8]]

private def witness48 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (4, 3), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 3), (2, 1), (0, 1), (3, 3), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(4, 2), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled48 : Vector Nat 10 := #v[0, 0, 70, 42, 102, 28, 16, 25, 16, 25]

private def vertices48 : Vector code48.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code48.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code48.extra 5))⟩]

private def edges48 : List (code48.Vertex × code48.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code48.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code48.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code48.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code48.extra 5))⟩, Sum.inl 4)]

private def code49 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 1, 1, 0, 3].get⟩

private def adj49 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 5, 6], [4, 5, 7], [1, 3, 6, 9], [2, 3], [2, 4], [3, 8], [7, 9], [4, 8]]

private def witness49 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled49 : Vector Nat 10 := #v[0, 0, 18, 22, 34, 10, 14, 6, 2, 8]

private def vertices49 : Vector code49.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code49.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code49.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code49.extra 5))⟩]

private def edges49 : List (code49.Vertex × code49.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code49.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code49.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code49.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code49.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code49.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code49.extra 5))⟩, Sum.inl 4)]

private def code50 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 1, 1, 1, 2].get⟩

private def adj50 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 5, 6], [5, 7, 8], [1, 6, 7, 9], [2, 3], [2, 4], [3, 4], [3, 9], [4, 8]]

private def witness50 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled50 : Vector Nat 10 := #v[0, 0, 21, 16, 31, 11, 16, 7, 4, 6]

private def vertices50 : Vector code50.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code50.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code50.extra 5))⟩]

private def edges50 : List (code50.Vertex × code50.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code50.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code50.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code50.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code50.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code50.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code50.extra 5))⟩, Sum.inl 4)]

private def code51 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 1, 2, 0, 2].get⟩

private def adj51 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 5, 6], [4, 5, 8], [1, 3, 7, 9], [2, 3], [2, 7], [4, 6], [3, 9], [4, 8]]

private def witness51 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 2), (1, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 2), (0, 1), (4, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(1, 1), (4, 2), (0, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(4, 2), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 2), (3, 1), (1, 1), (2, 2), (2, 1), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(5, 3), (2, 1), (4, 3), (2, 2), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled51 : Vector Nat 10 := #v[0, 0, 62, 72, 96, 49, 31, 41, 10, 11]

private def vertices51 : Vector code51.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code51.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code51.extra 5))⟩]

private def edges51 : List (code51.Vertex × code51.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code51.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code51.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code51.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code51.extra 5))⟩, Sum.inl 4)]

private def code52 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 1, 2, 1, 1].get⟩

private def adj52 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 5, 6], [5, 8, 9], [1, 7, 8, 9], [2, 3], [2, 7], [4, 6], [3, 4], [3, 4]]

private def witness52 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (1, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (0, 1), (4, 1), (3, 2), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 2), (2, 1), (0, 1), (2, 2), (1, 1), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled52 : Vector Nat 10 := #v[0, 0, 22, 17, 27, 14, 14, 16, 5, 5]

private def vertices52 : Vector code52.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code52.extra 5))⟩]

private def edges52 : List (code52.Vertex × code52.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code52.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code52.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code52.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code52.extra 5))⟩, Sum.inl 4)]

private def code53 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 2, 0, 0, 3].get⟩

private def adj53 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 4, 5], [4, 6, 7], [1, 2, 3, 9], [2, 6], [3, 5], [3, 8], [7, 9], [4, 8]]

private def witness53 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled53 : Vector Nat 10 := #v[0, 0, 23, 21, 39, 4, 5, 5, 2, 9]

private def vertices53 : Vector code53.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code53.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code53.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code53.extra 5))⟩]

private def edges53 : List (code53.Vertex × code53.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code53.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code53.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code53.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code53.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code53.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code53.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code53.extra 5))⟩, Sum.inl 4)]

private def code54 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 2, 0, 1, 2].get⟩

private def adj54 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 4, 5], [6, 7, 8], [1, 2, 7, 9], [2, 6], [3, 5], [3, 4], [3, 9], [4, 8]]

private def witness54 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (2, 1), (3, 1), (2, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(3, 1), (4, 2), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled54 : Vector Nat 10 := #v[0, 0, 25, 13, 35, 8, 7, 8, 4, 8]

private def vertices54 : Vector code54.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code54.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code54.extra 5))⟩]

private def edges54 : List (code54.Vertex × code54.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code54.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code54.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code54.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code54.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code54.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code54.extra 5))⟩, Sum.inl 4)]

private def code55 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 2, 1, 0, 2].get⟩

private def adj55 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 5, 7], [4, 6, 8], [1, 3, 7, 9], [2, 6], [3, 5], [2, 4], [3, 9], [4, 8]]

private def witness55 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (5, 3), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (4, 3), (3, 1)], #v[(4, 2), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (3, 2), (2, 1)], #v[(5, 3), (3, 2), (4, 3), (1, 1), (2, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (4, 3), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled55 : Vector Nat 10 := #v[0, 0, 65, 60, 105, 25, 32, 58, 8, 13]

private def vertices55 : Vector code55.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code55.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code55.extra 5))⟩]

private def edges55 : List (code55.Vertex × code55.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code55.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code55.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code55.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code55.extra 5))⟩, Sum.inl 4)]

private def code56 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 2, 1, 1, 1].get⟩

private def adj56 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 5, 7], [6, 8, 9], [1, 7, 8, 9], [2, 6], [3, 5], [2, 4], [3, 4], [3, 4]]

private def witness56 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (3, 2), (1, 1), (4, 1), (4, 2), (2, 1), (2, 1), (2, 1)], #v[(1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 2), (3, 1), (0, 1), (2, 2), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (3, 1), (3, 2), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 2), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled56 : Vector Nat 10 := #v[0, 0, 24, 13, 31, 10, 10, 20, 5, 5]

private def vertices56 : Vector code56.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code56.extra 5))⟩]

private def edges56 : List (code56.Vertex × code56.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code56.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code56.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code56.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code56.extra 5))⟩, Sum.inl 4)]

private def code57 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 3, 0, 0, 2].get⟩

private def adj57 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 4, 5], [4, 7, 8], [1, 2, 3, 9], [2, 6], [5, 7], [3, 6], [3, 9], [4, 8]]

private def witness57 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 2), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 2), (2, 1)], #v[(1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 3), (3, 1)], #v[(3, 1), (4, 2), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 3)], #v[(4, 2), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2)], #v[(4, 2), (3, 2), (3, 2), (1, 1), (2, 2), (4, 3), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 2), (1, 1), (3, 1), (4, 3), (3, 2), (1, 1), (0, 1)]]

private def scaled57 : Vector Nat 10 := #v[0, 0, 81, 62, 113, 26, 17, 27, 8, 14]

private def vertices57 : Vector code57.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code57.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code57.extra 5))⟩]

private def edges57 : List (code57.Vertex × code57.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code57.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code57.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code57.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code57.extra 5))⟩, Sum.inl 4)]

def keys : List (List ℕ) := [[32, 320, 560, 578, 832, 835],
  [32, 320, 560, 578, 833, 834],
  [32, 320, 560, 579, 832, 834],
  [32, 320, 560, 579, 833, 833],
  [32, 320, 561, 576, 832, 836],
  [32, 320, 561, 576, 833, 835],
  [32, 320, 561, 576, 834, 834],
  [32, 320, 561, 577, 832, 835],
  [32, 320, 561, 577, 833, 834],
  [32, 320, 561, 578, 832, 834],
  [32, 320, 561, 578, 833, 833],
  [32, 320, 562, 576, 832, 835],
  [32, 320, 562, 576, 833, 834],
  [32, 320, 562, 577, 832, 834],
  [32, 320, 562, 577, 833, 833],
  [32, 320, 563, 576, 832, 834]]

macro "mostafaReplayOrbit5At42N16" : term =>
  `(show MostafaFinal.ScoresOn 5 keys from
      MostafaFourCore.scoresOn_cons_of_compact code42 adj42 witness42 scaled42 2 vertices42 edges42 [32, 320, 560, 578, 832, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code43 adj43 witness43 scaled43 2 vertices43 edges43 [32, 320, 560, 578, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code44 adj44 witness44 scaled44 6 vertices44 edges44 [32, 320, 560, 579, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code45 adj45 witness45 scaled45 2 vertices45 edges45 [32, 320, 560, 579, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code46 adj46 witness46 scaled46 6 vertices46 edges46 [32, 320, 561, 576, 832, 836]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code47 adj47 witness47 scaled47 2 vertices47 edges47 [32, 320, 561, 576, 833, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code48 adj48 witness48 scaled48 6 vertices48 edges48 [32, 320, 561, 576, 834, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code49 adj49 witness49 scaled49 2 vertices49 edges49 [32, 320, 561, 577, 832, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code50 adj50 witness50 scaled50 2 vertices50 edges50 [32, 320, 561, 577, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code51 adj51 witness51 scaled51 6 vertices51 edges51 [32, 320, 561, 578, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code52 adj52 witness52 scaled52 2 vertices52 edges52 [32, 320, 561, 578, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code53 adj53 witness53 scaled53 2 vertices53 edges53 [32, 320, 562, 576, 832, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code54 adj54 witness54 scaled54 2 vertices54 edges54 [32, 320, 562, 576, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code55 adj55 witness55 scaled55 6 vertices55 edges55 [32, 320, 562, 577, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code56 adj56 witness56 scaled56 2 vertices56 edges56 [32, 320, 562, 577, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code57 adj57 witness57 scaled57 6 vertices57 edges57 [32, 320, 563, 576, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 5))

end Orbit5At42N16
