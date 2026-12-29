/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At42N16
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
namespace Orbit3At42N16

private def code42 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 1, 5].get⟩

private def adj42 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 5], [4, 5, 6, 10], [2, 3], [2, 3], [3, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness42 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (5, 4), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 4), (6, 4), (5, 4), (3, 2), (4, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled42 : Vector Nat 11 := #v[0, 36, 66, 110, 36, 36, 38, 18, 8, 18, 38]

private def vertices42 : Vector code42.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code42.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code42.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code42.extra 3))⟩]

private def edges42 : List (code42.Vertex × code42.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code42.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code42.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code42.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code42.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code42.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code42.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code42.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code42.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code42.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code42.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code42.extra 3))⟩, Sum.inl 2)]

private def code43 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 2, 4].get⟩

private def adj43 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 5], [4, 6, 7, 10], [2, 3], [2, 6], [3, 5], [3, 8], [7, 9], [8, 10], [3, 9]]

private def witness43 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled43 : Vector Nat 11 := #v[0, 9, 17, 26, 15, 3, 5, 7, 1, 1, 7]

private def vertices43 : Vector code43.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code43.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code43.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code43.extra 3))⟩]

private def edges43 : List (code43.Vertex × code43.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code43.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code43.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code43.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code43.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code43.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code43.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code43.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code43.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code43.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code43.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code43.extra 3))⟩, Sum.inl 2)]

private def code44 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 3, 3].get⟩

private def adj44 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 5], [4, 7, 8, 10], [2, 3], [2, 6], [5, 7], [3, 6], [3, 9], [8, 10], [3, 9]]

private def witness44 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (5, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled44 : Vector Nat 11 := #v[0, 36, 78, 98, 62, 20, 18, 26, 16, 2, 16]

private def vertices44 : Vector code44.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code44.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code44.extra 3))⟩]

private def edges44 : List (code44.Vertex × code44.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code44.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code44.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code44.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code44.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code44.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code44.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code44.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code44.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code44.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code44.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code44.extra 3))⟩, Sum.inl 2)]

private def code45 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 2, 2, 3].get⟩

private def adj45 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [5, 7, 8, 10], [2, 5], [3, 4], [2, 7], [3, 6], [3, 9], [8, 10], [3, 9]]

private def witness45 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (6, 2), (7, 4), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 4), (6, 4), (5, 4), (2, 2), (4, 2), (3, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled45 : Vector Nat 11 := #v[0, 36, 72, 94, 38, 42, 38, 42, 16, 2, 16]

private def vertices45 : Vector code45.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code45.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code45.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code45.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code45.extra 3))⟩]

private def edges45 : List (code45.Vertex × code45.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code45.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code45.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code45.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code45.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code45.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code45.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code45.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code45.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code45.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code45.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code45.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code45.extra 3))⟩, Sum.inl 2)]

private def code46 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 1, 5].get⟩

private def adj46 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6, 10], [2, 4], [4, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness46 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled46 : Vector Nat 11 := #v[0, 18, 42, 32, 54, 0, 19, 9, 4, 9, 19]

private def vertices46 : Vector code46.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code46.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code46.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code46.extra 3))⟩]

private def edges46 : List (code46.Vertex × code46.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code46.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code46.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code46.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code46.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code46.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code46.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code46.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code46.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code46.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inl 2)]

private def code47 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 2, 4].get⟩

private def adj47 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7, 10], [2, 6], [4, 5], [4, 8], [7, 9], [8, 10], [4, 9]]

private def witness47 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled47 : Vector Nat 11 := #v[0, 18, 47, 32, 54, 4, 5, 14, 2, 2, 14]

private def vertices47 : Vector code47.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code47.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code47.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code47.extra 3))⟩]

private def edges47 : List (code47.Vertex × code47.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code47.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code47.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code47.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code47.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code47.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code47.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code47.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code47.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code47.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inl 2)]

private def code48 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 3, 3].get⟩

private def adj48 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 7, 8, 10], [2, 6], [5, 7], [4, 6], [4, 9], [8, 10], [4, 9]]

private def witness48 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled48 : Vector Nat 11 := #v[0, 18, 50, 32, 51, 8, 2, 8, 8, 1, 8]

private def vertices48 : Vector code48.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code48.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code48.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code48.extra 3))⟩]

private def edges48 : List (code48.Vertex × code48.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code48.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code48.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code48.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code48.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code48.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code48.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code48.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code48.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code48.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inl 2)]

private def code49 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 1, 4].get⟩

private def adj49 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 6, 7, 10], [2, 4], [2, 4], [4, 8], [7, 9], [8, 10], [4, 9]]

private def witness49 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (4, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled49 : Vector Nat 11 := #v[0, 18, 43, 32, 51, 20, 20, 14, 2, 2, 14]

private def vertices49 : Vector code49.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code49.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code49.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code49.extra 3))⟩]

private def edges49 : List (code49.Vertex × code49.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code49.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code49.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code49.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code49.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code49.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inl 2)]

private def code50 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 2, 3].get⟩

private def adj50 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 7, 8, 10], [2, 4], [2, 7], [4, 6], [4, 9], [8, 10], [4, 9]]

private def witness50 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled50 : Vector Nat 11 := #v[0, 18, 44, 32, 45, 32, 8, 8, 8, 1, 8]

private def vertices50 : Vector code50.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code50.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code50.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code50.extra 3))⟩]

private def edges50 : List (code50.Vertex × code50.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code50.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code50.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code50.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code50.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code50.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code50.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code50.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code50.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code50.extra 3))⟩, Sum.inl 2)]

private def code51 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 0, 1, 4].get⟩

private def adj51 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 5], [2, 6, 7, 10], [2, 3], [2, 4], [4, 8], [7, 9], [8, 10], [4, 9]]

private def witness51 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled51 : Vector Nat 11 := #v[0, 9, 24, 16, 25, 21, 0, 7, 1, 1, 7]

private def vertices51 : Vector code51.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code51.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code51.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code51.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code51.extra 3))⟩]

private def edges51 : List (code51.Vertex × code51.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code51.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code51.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code51.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code51.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code51.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code51.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code51.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code51.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code51.extra 3))⟩, Sum.inl 2)]

private def code52 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 0, 2, 3].get⟩

private def adj52 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 5], [2, 7, 8, 10], [2, 3], [2, 7], [4, 6], [4, 9], [8, 10], [4, 9]]

private def witness52 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (4, 4), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled52 : Vector Nat 11 := #v[0, 36, 104, 64, 96, 84, 10, 8, 16, 2, 16]

private def vertices52 : Vector code52.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code52.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code52.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code52.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code52.extra 3))⟩]

private def edges52 : List (code52.Vertex × code52.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code52.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code52.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code52.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code52.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code52.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code52.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code52.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code52.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code52.extra 3))⟩, Sum.inl 2)]

private def code53 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 1, 1, 3].get⟩

private def adj53 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 6, 7], [1, 6], [5, 7, 8, 10], [2, 4], [2, 3], [2, 4], [4, 9], [8, 10], [4, 9]]

private def witness53 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (5, 1), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (4, 1), (6, 2), (7, 4), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (4, 4), (6, 4), (2, 2), (3, 2), (5, 4), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled53 : Vector Nat 11 := #v[0, 36, 98, 64, 88, 40, 84, 40, 16, 2, 16]

private def vertices53 : Vector code53.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code53.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code53.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code53.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩]

private def edges53 : List (code53.Vertex × code53.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code53.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code53.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code53.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code53.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code53.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code53.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code53.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code53.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code53.extra 3))⟩, Sum.inl 2)]

private def code54 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[4, 0, 1, 3].get⟩

private def adj54 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 5], [2, 6, 8, 10], [3, 7], [2, 4], [2, 5], [4, 9], [8, 10], [4, 9]]

private def witness54 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (5, 2), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled54 : Vector Nat 11 := #v[0, 18, 50, 32, 43, 42, 0, 48, 8, 1, 8]

private def vertices54 : Vector code54.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code54.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code54.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code54.extra 3))⟩]

private def edges54 : List (code54.Vertex × code54.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code54.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code54.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code54.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code54.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code54.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code54.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code54.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code54.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code54.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code54.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code54.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code54.extra 3))⟩, Sum.inl 2)]

private def code55 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 2, 7].get⟩

private def adj55 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 5, 11], [1, 4], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]

private def witness55 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2), (3, 2)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (6, 4), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled55 : Vector Nat 12 := #v[0, 56, 134, 4, 16, 58, 42, 26, 18, 26, 42, 58]

private def vertices55 : Vector code55.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code55.extra 3))⟩]

private def edges55 : List (code55.Vertex × code55.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code55.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code55.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code55.extra 3))⟩, Sum.inl 2)]

private def code56 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 3, 6].get⟩

private def adj56 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 5, 6, 11], [1, 4], [3, 5], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]

private def witness56 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled56 : Vector Nat 12 := #v[0, 17, 35, 2, 1, 7, 13, 8, 3, 3, 8, 13]

private def vertices56 : Vector code56.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code56.extra 3))⟩]

private def edges56 : List (code56.Vertex × code56.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code56.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code56.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code56.extra 3))⟩, Sum.inl 2)]

private def code57 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 4, 5].get⟩

private def adj57 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 6, 7, 11], [1, 4], [3, 5], [4, 6], [2, 5], [2, 8], [7, 9], [8, 10], [9, 11], [2, 10]]

private def witness57 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (5, 2), (6, 4), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled57 : Vector Nat 12 := #v[0, 78, 142, 24, 10, 18, 40, 44, 20, 8, 20, 44]

private def vertices57 : Vector code57.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code57.extra 3))⟩]

private def edges57 : List (code57.Vertex × code57.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code57.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code57.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code57.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[17, 289, 289, 549],
  [17, 289, 290, 548],
  [17, 289, 291, 547],
  [17, 290, 290, 547],
  [18, 288, 289, 549],
  [18, 288, 290, 548],
  [18, 288, 291, 547],
  [18, 289, 289, 548],
  [18, 289, 290, 547],
  [19, 288, 289, 548],
  [19, 288, 290, 547],
  [19, 289, 289, 547],
  [20, 288, 289, 547],
  [16, 288, 290, 551],
  [16, 288, 291, 550],
  [16, 288, 292, 549]]

macro "mostafaReplayOrbit3At42N16" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code42 adj42 witness42 scaled42 4 vertices42 edges42 [17, 289, 289, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code43 adj43 witness43 scaled43 1 vertices43 edges43 [17, 289, 290, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code44 adj44 witness44 scaled44 4 vertices44 edges44 [17, 289, 291, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code45 adj45 witness45 scaled45 4 vertices45 edges45 [17, 290, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code46 adj46 witness46 scaled46 2 vertices46 edges46 [18, 288, 289, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code47 adj47 witness47 scaled47 2 vertices47 edges47 [18, 288, 290, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code48 adj48 witness48 scaled48 2 vertices48 edges48 [18, 288, 291, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code49 adj49 witness49 scaled49 2 vertices49 edges49 [18, 289, 289, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code50 adj50 witness50 scaled50 2 vertices50 edges50 [18, 289, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code51 adj51 witness51 scaled51 1 vertices51 edges51 [19, 288, 289, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code52 adj52 witness52 scaled52 4 vertices52 edges52 [19, 288, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code53 adj53 witness53 scaled53 4 vertices53 edges53 [19, 289, 289, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code54 adj54 witness54 scaled54 2 vertices54 edges54 [20, 288, 289, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code55 adj55 witness55 scaled55 4 vertices55 edges55 [16, 288, 290, 551]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code56 adj56 witness56 scaled56 1 vertices56 edges56 [16, 288, 291, 550]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code57 adj57 witness57 scaled57 4 vertices57 edges57 [16, 288, 292, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At42N16
