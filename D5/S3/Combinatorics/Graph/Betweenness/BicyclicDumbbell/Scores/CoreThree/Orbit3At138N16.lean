/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At138N16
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
namespace Orbit3At138N16

private def code138 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 1, 2, 4].get⟩

private def adj138 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 6, 7], [1, 6], [5, 8, 9, 12], [2, 4], [2, 3], [2, 8], [4, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness138 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled138 : Vector Nat 13 := #v[0, 11, 33, 20, 34, 25, 27, 5, 5, 9, 1, 1, 9]

private def vertices138 : Vector code138.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code138.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code138.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code138.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code138.extra 3))⟩]

private def edges138 : List (code138.Vertex × code138.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code138.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code138.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code138.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code138.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code138.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code138.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code138.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code138.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code138.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code138.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code138.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inl 2)]

private def code139 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 1, 3, 3].get⟩

private def adj139 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 6, 7], [1, 6], [5, 9, 10, 12], [2, 4], [2, 3], [2, 8], [7, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness139 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (3, 1), (5, 1), (6, 1), (7, 2), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (3, 2), (5, 2), (5, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled139 : Vector Nat 13 := #v[0, 44, 142, 80, 126, 98, 108, 32, 22, 26, 20, 2, 20]

private def vertices139 : Vector code139.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code139.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code139.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code139.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code139.extra 3))⟩]

private def edges139 : List (code139.Vertex × code139.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code139.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code139.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code139.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code139.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code139.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code139.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code139.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code139.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code139.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inl 2)]

private def code140 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 2, 2, 3].get⟩

private def adj140 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [6, 9, 10, 12], [2, 6], [4, 5], [2, 3], [2, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness140 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 2), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 2), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (7, 2), (8, 4), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 2), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (6, 2), (7, 4), (6, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (0, 1), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (2, 1), (5, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (5, 4), (7, 4), (2, 2), (4, 2), (3, 2), (6, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (2, 1), (5, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled140 : Vector Nat 13 := #v[0, 44, 136, 80, 118, 62, 58, 108, 62, 58, 20, 2, 20]

private def vertices140 : Vector code140.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code140.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code140.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code140.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code140.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code140.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code140.extra 3))⟩]

private def edges140 : List (code140.Vertex × code140.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code140.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code140.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code140.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code140.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code140.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code140.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code140.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code140.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code140.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code140.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code140.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code140.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code140.extra 3))⟩, Sum.inl 2)]

private def code141 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[4, 0, 2, 4].get⟩

private def adj141 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 7, 9, 12], [3, 8], [2, 7], [4, 6], [2, 5], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness141 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (6, 1), (7, 2), (4, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (5, 1), (6, 2), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (5, 2), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (4, 2), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (5, 1), (4, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (5, 1), (4, 2), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled141 : Vector Nat 13 := #v[0, 22, 75, 40, 72, 54, 6, 5, 64, 18, 2, 2, 18]

private def vertices141 : Vector code141.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code141.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code141.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code141.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code141.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code141.extra 3))⟩]

private def edges141 : List (code141.Vertex × code141.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code141.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code141.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code141.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code141.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code141.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code141.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code141.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code141.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code141.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code141.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code141.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code141.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code141.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inl 2)]

private def code142 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[4, 0, 3, 3].get⟩

private def adj142 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 9], [1, 5], [2, 8, 10, 12], [3, 9], [2, 7], [6, 8], [4, 7], [2, 5], [4, 11], [10, 12], [4, 11]]

private def witness142 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (6, 1), (7, 1), (7, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (5, 2), (4, 2), (4, 2), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled142 : Vector Nat 13 := #v[0, 22, 78, 40, 67, 54, 12, 2, 8, 64, 10, 1, 10]

private def vertices142 : Vector code142.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code142.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code142.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code142.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code142.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code142.extra 3))⟩]

private def edges142 : List (code142.Vertex × code142.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code142.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code142.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code142.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code142.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code142.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code142.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code142.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code142.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code142.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code142.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code142.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code142.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code142.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code142.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inl 2)]

private def code143 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[4, 1, 1, 4].get⟩

private def adj143 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 6], [5, 7, 9, 12], [2, 4], [3, 8], [2, 4], [2, 6], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness143 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 2), (6, 1), (3, 1), (6, 1), (4, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 2), (5, 1), (2, 1), (5, 1), (3, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (1, 1), (4, 1), (2, 1), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (0, 1), (1, 1), (4, 2), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (3, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (5, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (6, 2), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (6, 2), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (5, 2), (2, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled143 : Vector Nat 13 := #v[0, 22, 71, 40, 67, 30, 54, 30, 64, 18, 2, 2, 18]

private def vertices143 : Vector code143.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code143.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code143.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code143.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code143.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code143.extra 3))⟩]

private def edges143 : List (code143.Vertex × code143.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code143.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code143.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code143.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code143.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code143.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code143.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code143.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code143.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code143.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code143.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code143.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code143.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inl 2)]

private def code144 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[4, 1, 2, 3].get⟩

private def adj144 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 8, 10, 12], [2, 4], [3, 9], [2, 8], [4, 7], [2, 6], [4, 11], [10, 12], [4, 11]]

private def witness144 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (3, 1), (6, 1), (7, 1), (4, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 2), (3, 2), (6, 2), (4, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled144 : Vector Nat 13 := #v[0, 22, 72, 40, 57, 48, 54, 12, 8, 64, 10, 1, 10]

private def vertices144 : Vector code144.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code144.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code144.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code144.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code144.extra 3))⟩]

private def edges144 : List (code144.Vertex × code144.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code144.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code144.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code144.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code144.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code144.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code144.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code144.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code144.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code144.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inl 2)]

private def code145 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[5, 0, 2, 3].get⟩

private def adj145 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 12], [1, 5], [2, 7, 9, 11], [3, 8], [2, 7], [4, 6], [5, 12], [4, 10], [9, 11], [4, 10], [2, 8]]

private def witness145 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (3, 1), (7, 1), (8, 2), (4, 1), (8, 1), (9, 2), (8, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (2, 1), (6, 1), (7, 2), (3, 1), (7, 1), (8, 2), (7, 1), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (1, 1), (5, 1), (6, 2), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (4, 1), (2, 2), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (0, 1), (4, 1), (5, 2), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (4, 1), (0, 1), (1, 1), (3, 1), (3, 2), (4, 4), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (5, 2), (1, 1), (0, 1), (4, 2), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (5, 1), (3, 2), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 2), (6, 2), (4, 4), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (5, 1), (3, 2), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]

private def scaled145 : Vector Nat 13 := #v[0, 44, 152, 80, 124, 108, 14, 8, 128, 20, 2, 20, 140]

private def vertices145 : Vector code145.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code145.extra 0))⟩]

private def edges145 : List (code145.Vertex × code145.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code145.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code145.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code145.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code145.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code145.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code145.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code145.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code145.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code145.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code145.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inl 2)]

private def code146 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[5, 1, 1, 3].get⟩

private def adj146 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 12], [1, 6], [5, 7, 9, 11], [2, 4], [3, 8], [2, 4], [6, 12], [4, 10], [9, 11], [4, 10], [2, 8]]

private def witness146 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 2), (7, 1), (3, 1), (7, 1), (4, 1), (9, 2), (10, 4), (9, 2), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 2), (6, 1), (2, 1), (6, 1), (3, 1), (8, 2), (9, 4), (8, 2), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 4), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 2), (5, 1), (1, 1), (5, 1), (2, 1), (7, 2), (8, 4), (7, 2), (3, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (0, 1), (1, 1), (5, 2), (1, 1), (4, 2), (1, 1), (2, 2), (1, 1), (3, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (0, 1), (4, 1), (1, 1), (6, 2), (7, 4), (6, 2), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (3, 1), (0, 1), (5, 2), (6, 4), (5, 2), (1, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (6, 2), (2, 1), (5, 2), (0, 1), (1, 1), (2, 2), (4, 2)], #v[(10, 4), (9, 4), (4, 4), (8, 4), (2, 2), (3, 2), (7, 4), (3, 2), (6, 4), (1, 1), (0, 1), (1, 1), (5, 4)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (6, 2), (2, 1), (5, 2), (2, 2), (1, 1), (0, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (2, 1), (1, 1), (4, 2), (5, 4), (4, 2), (0, 1)]]

private def scaled146 : Vector Nat 13 := #v[0, 44, 146, 80, 112, 56, 108, 56, 128, 20, 2, 20, 140]

private def vertices146 : Vector code146.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code146.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code146.extra 0))⟩]

private def edges146 : List (code146.Vertex × code146.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code146.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code146.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code146.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code146.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code146.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code146.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code146.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code146.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inl 2)]

private def code147 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 2, 0, 5].get⟩

private def adj147 : Vector (List (Fin 10)) 10 := #v[[2], [2, 3, 4], [0, 1, 5, 9], [1, 4], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [2, 8]]

private def witness147 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (4, 2), (3, 2), (5, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled147 : Vector Nat 10 := #v[0, 28, 50, 0, 0, 16, 8, 4, 8, 16]

private def vertices147 : Vector code147.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code147.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code147.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code147.extra 3))⟩]

private def edges147 : List (code147.Vertex × code147.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code147.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code147.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code147.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code147.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inl 2)]

private def code148 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 2, 1, 4].get⟩

private def adj148 : Vector (List (Fin 10)) 10 := #v[[2], [3, 4, 5], [0, 5, 6, 9], [1, 4], [1, 3], [1, 2], [2, 7], [6, 8], [7, 9], [2, 8]]

private def witness148 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled148 : Vector Nat 10 := #v[0, 14, 25, 0, 0, 18, 6, 1, 1, 6]

private def vertices148 : Vector code148.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code148.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code148.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code148.extra 3))⟩]

private def edges148 : List (code148.Vertex × code148.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code148.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code148.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code148.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code148.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code148.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code148.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code148.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code148.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code148.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code148.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inl 2)]

private def code149 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 2, 2, 3].get⟩

private def adj149 : Vector (List (Fin 10)) 10 := #v[[2], [3, 4, 5], [0, 6, 7, 9], [1, 4], [1, 3], [1, 6], [2, 5], [2, 8], [7, 9], [2, 8]]

private def witness149 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (5, 2), (2, 2), (6, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled149 : Vector Nat 10 := #v[0, 28, 47, 0, 0, 36, 40, 7, 1, 7]

private def vertices149 : Vector code149.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code149.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code149.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code149.extra 3))⟩]

private def edges149 : List (code149.Vertex × code149.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code149.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code149.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code149.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code149.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code149.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code149.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inl 2)]

private def code150 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 0, 4].get⟩

private def adj150 : Vector (List (Fin 10)) 10 := #v[[2], [2, 3, 5], [0, 1, 6, 9], [1, 4], [3, 5], [1, 4], [2, 7], [6, 8], [7, 9], [2, 8]]

private def witness150 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled150 : Vector Nat 10 := #v[0, 37, 50, 7, 1, 7, 12, 2, 2, 12]

private def vertices150 : Vector code150.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code150.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code150.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code150.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code150.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code150.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code150.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code150.extra 3))⟩]

private def edges150 : List (code150.Vertex × code150.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code150.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code150.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code150.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code150.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code150.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code150.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code150.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code150.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code150.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code150.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code150.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code150.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code150.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code150.extra 3))⟩, Sum.inl 2)]

private def code151 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 1, 3].get⟩

private def adj151 : Vector (List (Fin 10)) 10 := #v[[2], [3, 5, 6], [0, 6, 7, 9], [1, 4], [3, 5], [1, 4], [1, 2], [2, 8], [7, 9], [2, 8]]

private def witness151 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (4, 2), (2, 2), (5, 2), (6, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled151 : Vector Nat 10 := #v[0, 74, 94, 14, 2, 14, 80, 14, 2, 14]

private def vertices151 : Vector code151.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code151.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code151.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code151.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code151.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code151.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code151.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code151.extra 3))⟩]

private def edges151 : List (code151.Vertex × code151.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code151.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code151.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code151.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code151.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code151.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code151.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code151.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code151.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code151.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code151.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code151.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code151.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code151.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code151.extra 3))⟩, Sum.inl 2)]

private def code152 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 2, 2].get⟩

private def adj152 : Vector (List (Fin 10)) 10 := #v[[2], [3, 5, 6], [0, 7, 8, 9], [1, 4], [3, 5], [1, 4], [1, 7], [2, 6], [2, 9], [2, 8]]

private def witness152 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (6, 2)], #v[(5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled152 : Vector Nat 10 := #v[0, 37, 40, 7, 1, 7, 40, 40, 0, 0]

private def vertices152 : Vector code152.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code152.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code152.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code152.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code152.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code152.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code152.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code152.extra 3))⟩]

private def edges152 : List (code152.Vertex × code152.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code152.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code152.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code152.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code152.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code152.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code152.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code152.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code152.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code152.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code152.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code152.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code152.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code152.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code152.extra 3))⟩, Sum.inl 2)]

private def code153 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 0, 3].get⟩

private def adj153 : Vector (List (Fin 10)) 10 := #v[[2], [2, 3, 6], [0, 1, 7, 9], [1, 4], [3, 5], [4, 6], [1, 5], [2, 8], [7, 9], [2, 8]]

private def witness153 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled153 : Vector Nat 10 := #v[0, 42, 47, 12, 2, 2, 12, 7, 1, 7]

private def vertices153 : Vector code153.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code153.extra 3))⟩]

private def edges153 : List (code153.Vertex × code153.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code153.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code153.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code153.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code153.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code153.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code153.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code153.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code153.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code153.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[19, 289, 290, 548],
  [19, 289, 291, 547],
  [19, 290, 290, 547],
  [20, 288, 290, 548],
  [20, 288, 291, 547],
  [20, 289, 289, 548],
  [20, 289, 290, 547],
  [21, 288, 290, 547],
  [21, 289, 289, 547],
  [32, 274, 288, 549],
  [32, 274, 289, 548],
  [32, 274, 290, 547],
  [32, 275, 288, 548],
  [32, 275, 289, 547],
  [32, 275, 290, 546],
  [32, 276, 288, 547]]

macro "mostafaReplayOrbit3At138N16" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code138 adj138 witness138 scaled138 1 vertices138 edges138 [19, 289, 290, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code139 adj139 witness139 scaled139 4 vertices139 edges139 [19, 289, 291, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code140 adj140 witness140 scaled140 4 vertices140 edges140 [19, 290, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code141 adj141 witness141 scaled141 2 vertices141 edges141 [20, 288, 290, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code142 adj142 witness142 scaled142 2 vertices142 edges142 [20, 288, 291, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code143 adj143 witness143 scaled143 2 vertices143 edges143 [20, 289, 289, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code144 adj144 witness144 scaled144 2 vertices144 edges144 [20, 289, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code145 adj145 witness145 scaled145 4 vertices145 edges145 [21, 288, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code146 adj146 witness146 scaled146 4 vertices146 edges146 [21, 289, 289, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code147 adj147 witness147 scaled147 2 vertices147 edges147 [32, 274, 288, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code148 adj148 witness148 scaled148 1 vertices148 edges148 [32, 274, 289, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code149 adj149 witness149 scaled149 2 vertices149 edges149 [32, 274, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code150 adj150 witness150 scaled150 2 vertices150 edges150 [32, 275, 288, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code151 adj151 witness151 scaled151 4 vertices151 edges151 [32, 275, 289, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code152 adj152 witness152 scaled152 2 vertices152 edges152 [32, 275, 290, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code153 adj153 witness153 scaled153 2 vertices153 edges153 [32, 276, 288, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At138N16
