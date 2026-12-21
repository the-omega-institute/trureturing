/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At74N16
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
namespace Orbit3At74N16

private def code74 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 2, 5].get⟩

private def adj74 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 5], [4, 6, 7, 11], [2, 3], [2, 6], [3, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness74 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled74 : Vector Nat 12 := #v[0, 20, 38, 66, 36, 6, 12, 22, 10, 4, 10, 22]

private def vertices74 : Vector code74.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code74.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code74.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code74.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code74.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code74.extra 3))⟩]

private def edges74 : List (code74.Vertex × code74.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code74.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code74.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code74.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code74.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code74.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code74.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code74.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code74.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inl 2)]

private def code75 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 3, 4].get⟩

private def adj75 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 5], [4, 7, 8, 11], [2, 3], [2, 6], [5, 7], [3, 6], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness75 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled75 : Vector Nat 12 := #v[0, 20, 44, 64, 38, 10, 10, 16, 16, 2, 2, 16]

private def vertices75 : Vector code75.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code75.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code75.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code75.extra 3))⟩]

private def edges75 : List (code75.Vertex × code75.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code75.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code75.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code75.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code75.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code75.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code75.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code75.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code75.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inl 2)]

private def code76 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 4, 3].get⟩

private def adj76 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 5], [4, 8, 9, 11], [2, 3], [2, 6], [5, 7], [6, 8], [3, 7], [3, 10], [9, 11], [3, 10]]

private def witness76 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (5, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled76 : Vector Nat 12 := #v[0, 20, 48, 59, 38, 14, 10, 12, 18, 9, 1, 9]

private def vertices76 : Vector code76.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code76.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code76.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code76.extra 3))⟩]

private def edges76 : List (code76.Vertex × code76.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code76.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code76.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code76.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code76.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code76.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code76.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code76.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code76.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code76.extra 3))⟩, Sum.inl 2)]

private def code77 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 2, 2, 4].get⟩

private def adj77 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [5, 7, 8, 11], [2, 5], [3, 4], [2, 7], [3, 6], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness77 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled77 : Vector Nat 12 := #v[0, 20, 40, 62, 22, 26, 22, 26, 16, 2, 2, 16]

private def vertices77 : Vector code77.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code77.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code77.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code77.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code77.extra 3))⟩]

private def edges77 : List (code77.Vertex × code77.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code77.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code77.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code77.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code77.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code77.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code77.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code77.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code77.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code77.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code77.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code77.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code77.extra 3))⟩, Sum.inl 2)]

private def code78 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 2, 3, 3].get⟩

private def adj78 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [5, 8, 9, 11], [2, 5], [3, 4], [2, 7], [6, 8], [3, 7], [3, 10], [9, 11], [3, 10]]

private def witness78 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled78 : Vector Nat 12 := #v[0, 20, 42, 55, 32, 34, 14, 16, 18, 9, 1, 9]

private def vertices78 : Vector code78.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code78.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code78.extra 3))⟩]

private def edges78 : List (code78.Vertex × code78.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code78.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code78.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code78.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code78.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code78.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code78.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code78.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code78.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code78.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code78.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code78.extra 3))⟩, Sum.inl 2)]

private def code79 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 2, 5].get⟩

private def adj79 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7, 11], [2, 6], [4, 5], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness79 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 4), (4, 2), (3, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (5, 4), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled79 : Vector Nat 12 := #v[0, 40, 108, 72, 136, 8, 12, 44, 20, 8, 20, 44]

private def vertices79 : Vector code79.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code79.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code79.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code79.extra 3))⟩]

private def edges79 : List (code79.Vertex × code79.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code79.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code79.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code79.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code79.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code79.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code79.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code79.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code79.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code79.extra 3))⟩, Sum.inl 2)]

private def code80 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 3, 4].get⟩

private def adj80 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 7, 8, 11], [2, 6], [5, 7], [4, 6], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness80 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled80 : Vector Nat 12 := #v[0, 10, 29, 18, 33, 4, 1, 5, 8, 1, 1, 8]

private def vertices80 : Vector code80.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code80.extra 3))⟩]

private def edges80 : List (code80.Vertex × code80.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code80.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code80.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code80.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code80.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code80.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code80.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code80.extra 3))⟩, Sum.inl 2)]

private def code81 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 4, 3].get⟩

private def adj81 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 8, 9, 11], [2, 6], [5, 7], [6, 8], [4, 7], [4, 10], [9, 11], [4, 10]]

private def witness81 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (5, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled81 : Vector Nat 12 := #v[0, 40, 122, 72, 124, 32, 14, 14, 32, 18, 2, 18]

private def vertices81 : Vector code81.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code81.extra 3))⟩]

private def edges81 : List (code81.Vertex × code81.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code81.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code81.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code81.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code81.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code81.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code81.extra 3))⟩, Sum.inl 2)]

private def code82 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 1, 5].get⟩

private def adj82 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 6, 7, 11], [2, 4], [2, 4], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10]]

private def witness82 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (4, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (5, 4), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 4), (7, 4), (5, 4), (6, 4), (3, 2), (4, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled82 : Vector Nat 12 := #v[0, 40, 98, 72, 130, 48, 48, 44, 20, 8, 20, 44]

private def vertices82 : Vector code82.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code82.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code82.extra 3))⟩]

private def edges82 : List (code82.Vertex × code82.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code82.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code82.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code82.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code82.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code82.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code82.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code82.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code82.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code82.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code82.extra 3))⟩, Sum.inl 2)]

private def code83 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 2, 4].get⟩

private def adj83 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 7, 8, 11], [2, 4], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness83 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled83 : Vector Nat 12 := #v[0, 10, 25, 18, 30, 20, 4, 5, 8, 1, 1, 8]

private def vertices83 : Vector code83.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code83.extra 3))⟩]

private def edges83 : List (code83.Vertex × code83.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code83.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code83.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code83.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code83.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code83.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code83.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code83.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code83.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inl 2)]

private def code84 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 3, 3].get⟩

private def adj84 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 8, 9, 11], [2, 4], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [4, 10]]

private def witness84 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (5, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled84 : Vector Nat 12 := #v[0, 40, 110, 72, 112, 80, 26, 20, 26, 18, 2, 18]

private def vertices84 : Vector code84.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code84.extra 3))⟩]

private def edges84 : List (code84.Vertex × code84.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code84.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code84.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code84.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code84.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code84.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code84.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code84.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inl 2)]

private def code85 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 2, 2, 3].get⟩

private def adj85 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [6, 8, 9, 11], [2, 6], [4, 5], [2, 8], [4, 7], [4, 10], [9, 11], [4, 10]]

private def witness85 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (4, 1), (5, 1), (4, 1), (5, 1), (7, 2), (8, 4), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (6, 2), (7, 4), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 4), (7, 4), (5, 4), (6, 4), (2, 2), (4, 2), (3, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled85 : Vector Nat 12 := #v[0, 40, 104, 72, 106, 50, 50, 50, 50, 18, 2, 18]

private def vertices85 : Vector code85.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code85.extra 3))⟩]

private def edges85 : List (code85.Vertex × code85.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code85.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code85.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code85.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code85.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code85.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inl 2)]

private def code86 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 0, 2, 4].get⟩

private def adj86 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 6], [1, 5], [2, 7, 8, 11], [2, 3], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness86 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled86 : Vector Nat 12 := #v[0, 20, 61, 36, 63, 48, 5, 5, 16, 2, 2, 16]

private def vertices86 : Vector code86.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code86.extra 3))⟩]

private def edges86 : List (code86.Vertex × code86.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code86.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code86.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code86.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code86.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code86.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code86.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code86.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inl 2)]

private def code87 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 0, 3, 3].get⟩

private def adj87 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 6], [1, 5], [2, 8, 9, 11], [2, 3], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [4, 10]]

private def witness87 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (4, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled87 : Vector Nat 12 := #v[0, 20, 64, 36, 59, 48, 10, 2, 8, 9, 1, 9]

private def vertices87 : Vector code87.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code87.extra 3))⟩]

private def edges87 : List (code87.Vertex × code87.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code87.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code87.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code87.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code87.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code87.extra 3))⟩, Sum.inl 2)]

private def code88 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 1, 1, 4].get⟩

private def adj88 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 6, 7], [1, 6], [5, 7, 8, 11], [2, 4], [2, 3], [2, 4], [4, 9], [8, 10], [9, 11], [4, 10]]

private def witness88 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (5, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (4, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (3, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled88 : Vector Nat 12 := #v[0, 20, 57, 36, 59, 25, 48, 25, 16, 2, 2, 16]

private def vertices88 : Vector code88.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code88.extra 3))⟩]

private def edges88 : List (code88.Vertex × code88.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code88.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code88.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code88.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code88.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code88.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code88.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code88.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code88.extra 3))⟩, Sum.inl 2)]

private def code89 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 1, 2, 3].get⟩

private def adj89 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 6, 7], [1, 6], [5, 8, 9, 11], [2, 4], [2, 3], [2, 8], [4, 7], [4, 10], [9, 11], [4, 10]]

private def witness89 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (3, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled89 : Vector Nat 12 := #v[0, 20, 58, 36, 51, 40, 48, 10, 8, 9, 1, 9]

private def vertices89 : Vector code89.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code89.extra 3))⟩]

private def edges89 : List (code89.Vertex × code89.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code89.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code89.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code89.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code89.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code89.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code89.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[17, 289, 290, 549],
  [17, 289, 291, 548],
  [17, 289, 292, 547],
  [17, 290, 290, 548],
  [17, 290, 291, 547],
  [18, 288, 290, 549],
  [18, 288, 291, 548],
  [18, 288, 292, 547],
  [18, 289, 289, 549],
  [18, 289, 290, 548],
  [18, 289, 291, 547],
  [18, 290, 290, 547],
  [19, 288, 290, 548],
  [19, 288, 291, 547],
  [19, 289, 289, 548],
  [19, 289, 290, 547]]

macro "mostafaReplayOrbit3At74N16" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code74 adj74 witness74 scaled74 2 vertices74 edges74 [17, 289, 290, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code75 adj75 witness75 scaled75 2 vertices75 edges75 [17, 289, 291, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code76 adj76 witness76 scaled76 2 vertices76 edges76 [17, 289, 292, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code77 adj77 witness77 scaled77 2 vertices77 edges77 [17, 290, 290, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code78 adj78 witness78 scaled78 2 vertices78 edges78 [17, 290, 291, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code79 adj79 witness79 scaled79 4 vertices79 edges79 [18, 288, 290, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code80 adj80 witness80 scaled80 1 vertices80 edges80 [18, 288, 291, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code81 adj81 witness81 scaled81 4 vertices81 edges81 [18, 288, 292, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code82 adj82 witness82 scaled82 4 vertices82 edges82 [18, 289, 289, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code83 adj83 witness83 scaled83 1 vertices83 edges83 [18, 289, 290, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code84 adj84 witness84 scaled84 4 vertices84 edges84 [18, 289, 291, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code85 adj85 witness85 scaled85 4 vertices85 edges85 [18, 290, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code86 adj86 witness86 scaled86 2 vertices86 edges86 [19, 288, 290, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code87 adj87 witness87 scaled87 2 vertices87 edges87 [19, 288, 291, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code88 adj88 witness88 scaled88 2 vertices88 edges88 [19, 289, 289, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code89 adj89 witness89 scaled89 2 vertices89 edges89 [19, 289, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At74N16
