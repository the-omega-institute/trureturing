/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At218N16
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
namespace Orbit3At218N16

private def code218 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 3, 0, 5].get⟩

private def adj218 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 8, 12], [2, 6], [5, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness218 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (4, 2), (3, 2), (5, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled218 : Vector Nat 13 := #v[0, 44, 110, 80, 196, 20, 2, 20, 50, 22, 8, 22, 50]

private def vertices218 : Vector code218.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code218.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code218.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code218.extra 3))⟩]

private def edges218 : List (code218.Vertex × code218.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code218.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code218.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code218.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code218.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code218.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code218.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code218.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code218.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code218.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code218.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code218.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code218.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code218.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code218.extra 3))⟩, Sum.inl 2)]

private def code219 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 3, 1, 4].get⟩

private def adj219 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 4], [3, 8, 9, 12], [2, 6], [5, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness219 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled219 : Vector Nat 13 := #v[0, 22, 55, 40, 96, 10, 1, 10, 64, 18, 2, 2, 18]

private def vertices219 : Vector code219.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code219.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code219.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code219.extra 3))⟩]

private def edges219 : List (code219.Vertex × code219.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code219.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code219.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code219.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code219.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code219.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code219.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code219.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code219.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code219.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code219.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code219.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code219.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code219.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code219.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code219.extra 3))⟩, Sum.inl 2)]

private def code220 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 3, 2, 3].get⟩

private def adj220 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 4], [3, 9, 10, 12], [2, 6], [5, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [4, 11]]

private def witness220 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (5, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (2, 2), (6, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled220 : Vector Nat 13 := #v[0, 44, 110, 80, 182, 20, 2, 20, 128, 140, 20, 2, 20]

private def vertices220 : Vector code220.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code220.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code220.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code220.extra 3))⟩]

private def edges220 : List (code220.Vertex × code220.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code220.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code220.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code220.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code220.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code220.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code220.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code220.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code220.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code220.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code220.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code220.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code220.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code220.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code220.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code220.extra 3))⟩, Sum.inl 2)]

private def code221 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 4, 0, 4].get⟩

private def adj221 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 8], [1, 4], [2, 3, 9, 12], [2, 6], [5, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness221 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled221 : Vector Nat 13 := #v[0, 11, 33, 20, 48, 9, 1, 1, 9, 9, 1, 1, 9]

private def vertices221 : Vector code221.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code221.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code221.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code221.extra 3))⟩]

private def edges221 : List (code221.Vertex × code221.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code221.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code221.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code221.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code221.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code221.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code221.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code221.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code221.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code221.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code221.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code221.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code221.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code221.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code221.extra 3))⟩, Sum.inl 2)]

private def code222 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 4, 1, 3].get⟩

private def adj222 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 9], [1, 4], [3, 8, 10, 12], [2, 6], [5, 7], [6, 9], [2, 4], [2, 7], [4, 11], [10, 12], [4, 11]]

private def witness222 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (4, 1), (6, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (4, 2), (3, 2), (2, 2), (5, 2), (6, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled222 : Vector Nat 13 := #v[0, 22, 66, 40, 91, 18, 2, 2, 70, 18, 10, 1, 10]

private def vertices222 : Vector code222.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code222.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code222.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code222.extra 3))⟩]

private def edges222 : List (code222.Vertex × code222.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code222.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code222.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code222.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code222.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code222.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code222.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code222.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code222.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code222.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code222.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code222.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code222.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code222.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code222.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code222.extra 3))⟩, Sum.inl 2)]

private def code223 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 5, 0, 3].get⟩

private def adj223 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 12], [1, 4], [2, 3, 9, 11], [2, 6], [5, 7], [6, 8], [7, 12], [4, 10], [9, 11], [4, 10], [2, 8]]

private def witness223 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (4, 1), (5, 2), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]

private def scaled223 : Vector Nat 13 := #v[0, 44, 148, 80, 182, 50, 22, 8, 22, 20, 2, 20, 50]

private def vertices223 : Vector code223.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code223.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code223.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code223.extra 1))⟩]

private def edges223 : List (code223.Vertex × code223.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code223.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code223.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code223.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code223.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code223.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code223.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code223.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code223.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code223.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code223.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code223.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code223.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code223.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code223.extra 3))⟩, Sum.inl 2)]

private def code224 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[3, 3, 0, 4].get⟩

private def adj224 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 8], [1, 7], [2, 7, 9, 12], [2, 6], [5, 8], [3, 4], [2, 6], [4, 10], [9, 11], [10, 12], [4, 11]]

private def witness224 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 2), (3, 1), (6, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 2), (2, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (1, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (3, 2), (1, 1), (0, 1), (4, 2), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 2), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (5, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (5, 2), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled224 : Vector Nat 13 := #v[0, 22, 55, 40, 98, 10, 1, 54, 10, 18, 2, 2, 18]

private def vertices224 : Vector code224.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code224.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code224.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code224.extra 0))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code224.extra 3))⟩]

private def edges224 : List (code224.Vertex × code224.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code224.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code224.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code224.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code224.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code224.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code224.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code224.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code224.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code224.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code224.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code224.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code224.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code224.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code224.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code224.extra 3))⟩, Sum.inl 2)]

private def code225 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[3, 3, 1, 3].get⟩

private def adj225 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [7, 9, 10, 12], [2, 6], [5, 8], [3, 4], [2, 6], [2, 4], [4, 11], [10, 12], [4, 11]]

private def witness225 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (4, 1), (7, 1), (8, 2), (3, 1), (7, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (6, 1), (7, 2), (2, 1), (6, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 2), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (5, 1), (6, 2), (1, 1), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (0, 1), (1, 1), (4, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (4, 2), (1, 1), (0, 1), (5, 2), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (4, 1), (5, 2), (0, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (2, 2), (1, 1), (4, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (4, 2), (2, 2), (5, 2), (6, 4), (3, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled225 : Vector Nat 13 := #v[0, 44, 110, 80, 190, 20, 2, 108, 20, 128, 20, 2, 20]

private def vertices225 : Vector code225.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code225.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code225.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code225.extra 0))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code225.extra 3))⟩]

private def edges225 : List (code225.Vertex × code225.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code225.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code225.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code225.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code225.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code225.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code225.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code225.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code225.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code225.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code225.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code225.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code225.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code225.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code225.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code225.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code225.extra 3))⟩, Sum.inl 2)]

private def code226 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[3, 4, 0, 3].get⟩

private def adj226 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 9], [1, 7], [2, 7, 10, 12], [2, 6], [5, 8], [3, 4], [6, 9], [2, 8], [4, 11], [10, 12], [4, 11]]

private def witness226 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 1), (3, 1), (7, 1), (6, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 1), (2, 1), (6, 1), (5, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (1, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (0, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (5, 2), (3, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled226 : Vector Nat 13 := #v[0, 22, 66, 40, 95, 18, 2, 54, 2, 18, 10, 1, 10]

private def vertices226 : Vector code226.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code226.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code226.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code226.extra 0))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code226.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code226.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code226.extra 3))⟩]

private def edges226 : List (code226.Vertex × code226.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code226.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code226.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code226.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code226.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code226.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code226.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code226.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code226.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code226.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code226.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code226.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code226.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code226.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code226.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code226.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code226.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code226.extra 3))⟩, Sum.inl 2)]

private def code227 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[4, 3, 0, 3].get⟩

private def adj227 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 8], [1, 7], [2, 9, 10, 12], [2, 6], [5, 8], [3, 9], [2, 6], [4, 7], [4, 11], [10, 12], [4, 11]]

private def witness227 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (7, 1), (8, 2), (3, 1), (7, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (6, 1), (7, 2), (2, 1), (6, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (2, 2), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (5, 1), (6, 2), (1, 1), (5, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (0, 1), (1, 1), (4, 1), (2, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (3, 2), (1, 1), (0, 1), (5, 2), (1, 1), (4, 2), (4, 2), (5, 4), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (0, 1), (4, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 2), (1, 1), (4, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (5, 4), (4, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled227 : Vector Nat 13 := #v[0, 44, 110, 80, 190, 20, 2, 108, 20, 128, 20, 2, 20]

private def vertices227 : Vector code227.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code227.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code227.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code227.extra 3))⟩]

private def edges227 : List (code227.Vertex × code227.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code227.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code227.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code227.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code227.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code227.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code227.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code227.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code227.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code227.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code227.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code227.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code227.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code227.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code227.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code227.extra 3))⟩, Sum.inl 2)]

private def code228 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 1, 6].get⟩

private def adj228 : Vector (List (Fin 10)) 10 := #v[[2], [2, 3, 4], [0, 1, 3, 9], [1, 2], [1, 5], [4, 6], [5, 7], [6, 8], [7, 9], [2, 8]]

private def witness228 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled228 : Vector Nat 10 := #v[0, 20, 31, 0, 16, 12, 9, 10, 14, 18]

private def vertices228 : Vector code228.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code228.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code228.extra 3))⟩]

private def edges228 : List (code228.Vertex × code228.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code228.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code228.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code228.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code228.extra 3))⟩, Sum.inl 2)]

private def code229 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 2, 5].get⟩

private def adj229 : Vector (List (Fin 10)) 10 := #v[[2], [2, 3, 5], [0, 1, 4, 9], [1, 4], [2, 3], [1, 6], [5, 7], [6, 8], [7, 9], [2, 8]]

private def witness229 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled229 : Vector Nat 10 := #v[0, 24, 35, 3, 4, 14, 8, 6, 10, 16]

private def vertices229 : Vector code229.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code229.extra 3))⟩]

private def edges229 : List (code229.Vertex × code229.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code229.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code229.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code229.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code229.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code229.extra 3))⟩, Sum.inl 2)]

private def code230 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 3, 4].get⟩

private def adj230 : Vector (List (Fin 10)) 10 := #v[[2], [2, 3, 6], [0, 1, 5, 9], [1, 4], [3, 5], [2, 4], [1, 7], [6, 8], [7, 9], [2, 8]]

private def witness230 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (2, 1), (3, 2), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 2), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled230 : Vector Nat 10 := #v[0, 26, 37, 6, 2, 8, 11, 5, 6, 13]

private def vertices230 : Vector code230.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code230.extra 3))⟩]

private def edges230 : List (code230.Vertex × code230.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code230.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code230.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code230.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code230.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code230.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code230.extra 3))⟩, Sum.inl 2)]

private def code231 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 1, 5].get⟩

private def adj231 : Vector (List (Fin 10)) 10 := #v[[2], [3, 4, 5], [0, 3, 4, 9], [1, 2], [1, 2], [1, 6], [5, 7], [6, 8], [7, 9], [2, 8]]

private def witness231 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 3), (2, 1), (4, 3), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled231 : Vector Nat 10 := #v[0, 57, 95, 23, 23, 40, 28, 26, 36, 50]

private def vertices231 : Vector code231.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code231.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code231.extra 3))⟩]

private def edges231 : List (code231.Vertex × code231.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code231.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code231.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code231.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code231.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code231.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code231.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code231.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code231.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code231.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code231.extra 3))⟩, Sum.inl 2)]

private def code232 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 2, 4].get⟩

private def adj232 : Vector (List (Fin 10)) 10 := #v[[2], [3, 4, 6], [0, 3, 5, 9], [1, 2], [1, 5], [2, 4], [1, 7], [6, 8], [7, 9], [2, 8]]

private def witness232 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled232 : Vector Nat 10 := #v[0, 18, 32, 10, 5, 7, 10, 7, 9, 14]

private def vertices232 : Vector code232.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code232.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code232.extra 3))⟩]

private def edges232 : List (code232.Vertex × code232.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code232.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code232.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code232.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code232.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code232.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code232.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code232.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code232.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code232.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code232.extra 3))⟩, Sum.inl 2)]

private def code233 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 3, 3].get⟩

private def adj233 : Vector (List (Fin 10)) 10 := #v[[2], [3, 4, 7], [0, 3, 6, 9], [1, 2], [1, 5], [4, 6], [2, 5], [1, 8], [7, 9], [2, 8]]

private def witness233 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled233 : Vector Nat 10 := #v[0, 59, 101, 34, 23, 19, 32, 23, 19, 32]

private def vertices233 : Vector code233.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code233.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code233.extra 3))⟩]

private def edges233 : List (code233.Vertex × code233.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code233.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code233.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code233.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code233.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code233.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code233.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code233.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code233.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code233.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code233.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[34, 275, 288, 549],
  [34, 275, 289, 548],
  [34, 275, 290, 547],
  [34, 276, 288, 548],
  [34, 276, 289, 547],
  [34, 277, 288, 547],
  [35, 275, 288, 548],
  [35, 275, 289, 547],
  [35, 276, 288, 547],
  [36, 275, 288, 547],
  [32, 288, 289, 294],
  [32, 288, 290, 293],
  [32, 288, 291, 292],
  [32, 289, 289, 293],
  [32, 289, 290, 292],
  [32, 289, 291, 291]]

macro "mostafaReplayOrbit3At218N16" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code218 adj218 witness218 scaled218 4 vertices218 edges218 [34, 275, 288, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code219 adj219 witness219 scaled219 2 vertices219 edges219 [34, 275, 289, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code220 adj220 witness220 scaled220 4 vertices220 edges220 [34, 275, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code221 adj221 witness221 scaled221 1 vertices221 edges221 [34, 276, 288, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code222 adj222 witness222 scaled222 2 vertices222 edges222 [34, 276, 289, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code223 adj223 witness223 scaled223 4 vertices223 edges223 [34, 277, 288, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code224 adj224 witness224 scaled224 2 vertices224 edges224 [35, 275, 288, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code225 adj225 witness225 scaled225 4 vertices225 edges225 [35, 275, 289, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code226 adj226 witness226 scaled226 2 vertices226 edges226 [35, 276, 288, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code227 adj227 witness227 scaled227 4 vertices227 edges227 [36, 275, 288, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code228 adj228 witness228 scaled228 2 vertices228 edges228 [32, 288, 289, 294]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code229 adj229 witness229 scaled229 2 vertices229 edges229 [32, 288, 290, 293]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code230 adj230 witness230 scaled230 2 vertices230 edges230 [32, 288, 291, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code231 adj231 witness231 scaled231 6 vertices231 edges231 [32, 289, 289, 293]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code232 adj232 witness232 scaled232 2 vertices232 edges232 [32, 289, 290, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code233 adj233 witness233 scaled233 6 vertices233 edges233 [32, 289, 291, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At218N16
