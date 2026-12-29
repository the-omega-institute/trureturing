/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At154N16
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
namespace Orbit3At154N16

private def code154 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 1, 2].get⟩

private def adj154 : Vector (List (Fin 10)) 10 := #v[[2], [3, 6, 7], [0, 6, 8, 9], [1, 4], [3, 5], [4, 7], [1, 2], [1, 5], [2, 9], [2, 8]]

private def witness154 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (5, 1)], #v[(5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1)]]

private def scaled154 : Vector Nat 10 := #v[0, 21, 20, 6, 1, 1, 20, 6, 0, 0]

private def vertices154 : Vector code154.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩]

private def edges154 : List (code154.Vertex × code154.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code154.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code154.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code154.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code154.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code154.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code154.extra 3))⟩, Sum.inl 2)]

private def code155 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 5, 0, 2].get⟩

private def adj155 : Vector (List (Fin 10)) 10 := #v[[2], [2, 3, 9], [0, 1, 7, 8], [1, 4], [3, 5], [4, 6], [5, 9], [2, 8], [2, 7], [1, 6]]

private def witness155 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 2)], #v[(5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (5, 2), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1)]]

private def scaled155 : Vector Nat 10 := #v[0, 44, 40, 16, 8, 4, 8, 0, 0, 16]

private def vertices155 : Vector code155.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code155.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code155.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code155.extra 1))⟩]

private def edges155 : List (code155.Vertex × code155.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code155.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code155.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code155.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code155.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code155.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code155.extra 3))⟩, Sum.inl 2)]

private def code156 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 2, 0, 4].get⟩

private def adj156 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2, 6, 9], [2, 5], [2, 4], [3, 7], [6, 8], [7, 9], [3, 8]]

private def witness156 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled156 : Vector Nat 10 := #v[0, 8, 14, 27, 0, 0, 6, 1, 1, 6]

private def vertices156 : Vector code156.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code156.extra 3))⟩]

private def edges156 : List (code156.Vertex × code156.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code156.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code156.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code156.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code156.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code156.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code156.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code156.extra 3))⟩, Sum.inl 2)]

private def code157 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 2, 1, 3].get⟩

private def adj157 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 6, 7, 9], [2, 5], [2, 4], [2, 3], [3, 8], [7, 9], [3, 8]]

private def witness157 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (4, 2), (2, 2), (5, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled157 : Vector Nat 10 := #v[0, 16, 28, 53, 0, 0, 36, 7, 1, 7]

private def vertices157 : Vector code157.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code157.extra 3))⟩]

private def edges157 : List (code157.Vertex × code157.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code157.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code157.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code157.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code157.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code157.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code157.extra 3))⟩, Sum.inl 2)]

private def code158 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 0, 3].get⟩

private def adj158 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 7, 9], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [3, 8]]

private def witness158 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (5, 4), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled158 : Vector Nat 10 := #v[0, 32, 74, 106, 14, 2, 14, 14, 2, 14]

private def vertices158 : Vector code158.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code158.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code158.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code158.extra 3))⟩]

private def edges158 : List (code158.Vertex × code158.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code158.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code158.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code158.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code158.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code158.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code158.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code158.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code158.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code158.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code158.extra 3))⟩, Sum.inl 2)]

private def code159 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 1, 2].get⟩

private def adj159 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 7], [1, 7, 8, 9], [2, 5], [4, 6], [2, 5], [2, 3], [3, 9], [3, 8]]

private def witness159 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (4, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled159 : Vector Nat 10 := #v[0, 16, 37, 48, 7, 1, 7, 40, 0, 0]

private def vertices159 : Vector code159.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code159.extra 3))⟩]

private def edges159 : List (code159.Vertex × code159.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code159.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code159.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code159.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code159.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code159.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code159.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code159.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code159.extra 3))⟩, Sum.inl 2)]

private def code160 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 4, 0, 2].get⟩

private def adj160 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 7], [1, 2, 8, 9], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [3, 8]]

private def witness160 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled160 : Vector Nat 10 := #v[0, 8, 21, 24, 6, 1, 1, 6, 0, 0]

private def vertices160 : Vector code160.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code160.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code160.extra 3))⟩]

private def edges160 : List (code160.Vertex × code160.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code160.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code160.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code160.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code160.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code160.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code160.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code160.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code160.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code160.extra 3))⟩, Sum.inl 2)]

private def code161 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 2, 0, 3].get⟩

private def adj161 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 4], [2, 3, 7, 9], [2, 6], [2, 5], [4, 8], [7, 9], [4, 8]]

private def witness161 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled161 : Vector Nat 10 := #v[0, 16, 28, 28, 55, 0, 0, 7, 1, 7]

private def vertices161 : Vector code161.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code161.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code161.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code161.extra 3))⟩]

private def edges161 : List (code161.Vertex × code161.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code161.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code161.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code161.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code161.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code161.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code161.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code161.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code161.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code161.extra 3))⟩, Sum.inl 2)]

private def code162 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 3, 0, 2].get⟩

private def adj162 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 8, 9], [2, 6], [5, 7], [2, 6], [4, 9], [4, 8]]

private def witness162 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]

private def scaled162 : Vector Nat 10 := #v[0, 16, 37, 28, 52, 7, 1, 7, 0, 0]

private def vertices162 : Vector code162.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code162.extra 3))⟩]

private def edges162 : List (code162.Vertex × code162.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code162.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code162.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code162.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code162.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code162.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code162.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code162.extra 3))⟩, Sum.inl 2)]

private def code163 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 0, 5].get⟩

private def adj163 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 5], [0, 1, 6, 10], [1, 4], [3, 5], [1, 4], [2, 7], [6, 8], [7, 9], [8, 10], [2, 9]]

private def witness163 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (4, 2), (3, 2), (5, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled163 : Vector Nat 11 := #v[0, 86, 124, 16, 2, 16, 38, 18, 8, 18, 38]

private def vertices163 : Vector code163.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code163.extra 3))⟩]

private def edges163 : List (code163.Vertex × code163.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code163.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code163.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code163.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code163.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code163.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code163.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code163.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code163.extra 3))⟩, Sum.inl 2)]

private def code164 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 1, 4].get⟩

private def adj164 : Vector (List (Fin 11)) 11 := #v[[2], [3, 5, 6], [0, 6, 7, 10], [1, 4], [3, 5], [1, 4], [1, 2], [2, 8], [7, 9], [8, 10], [2, 9]]

private def witness164 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled164 : Vector Nat 11 := #v[0, 43, 60, 8, 1, 8, 48, 14, 2, 2, 14]

private def vertices164 : Vector code164.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code164.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code164.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code164.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code164.extra 3))⟩]

private def edges164 : List (code164.Vertex × code164.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code164.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code164.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code164.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code164.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code164.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code164.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code164.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code164.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code164.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code164.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code164.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code164.extra 3))⟩, Sum.inl 2)]

private def code165 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 2, 3].get⟩

private def adj165 : Vector (List (Fin 11)) 11 := #v[[2], [3, 5, 6], [0, 7, 8, 10], [1, 4], [3, 5], [1, 4], [1, 7], [2, 6], [2, 9], [8, 10], [2, 9]]

private def witness165 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (5, 2), (2, 2), (6, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled165 : Vector Nat 11 := #v[0, 86, 110, 16, 2, 16, 96, 100, 16, 2, 16]

private def vertices165 : Vector code165.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code165.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code165.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code165.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code165.extra 3))⟩]

private def edges165 : List (code165.Vertex × code165.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code165.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code165.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code165.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code165.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code165.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code165.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code165.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code165.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code165.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code165.extra 3))⟩, Sum.inl 2)]

private def code166 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 0, 4].get⟩

private def adj166 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 6], [0, 1, 7, 10], [1, 4], [3, 5], [4, 6], [1, 5], [2, 8], [7, 9], [8, 10], [2, 9]]

private def witness166 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled166 : Vector Nat 11 := #v[0, 25, 30, 7, 1, 1, 7, 7, 1, 1, 7]

private def vertices166 : Vector code166.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code166.extra 3))⟩]

private def edges166 : List (code166.Vertex × code166.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code166.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code166.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code166.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code166.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code166.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code166.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code166.extra 3))⟩, Sum.inl 2)]

private def code167 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 1, 3].get⟩

private def adj167 : Vector (List (Fin 11)) 11 := #v[[2], [3, 6, 7], [0, 6, 8, 10], [1, 4], [3, 5], [4, 7], [1, 2], [1, 5], [2, 9], [8, 10], [2, 9]]

private def witness167 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (4, 2), (2, 2), (5, 2), (6, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled167 : Vector Nat 11 := #v[0, 50, 55, 14, 2, 2, 50, 14, 8, 1, 8]

private def vertices167 : Vector code167.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code167.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code167.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code167.extra 3))⟩]

private def edges167 : List (code167.Vertex × code167.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code167.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code167.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code167.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code167.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code167.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code167.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code167.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code167.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code167.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code167.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code167.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code167.extra 3))⟩, Sum.inl 2)]

private def code168 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 5, 0, 3].get⟩

private def adj168 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 10], [0, 1, 7, 9], [1, 4], [3, 5], [4, 6], [5, 10], [2, 8], [7, 9], [2, 8], [1, 6]]

private def witness168 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 2)], #v[(5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1)], #v[(3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]

private def scaled168 : Vector Nat 11 := #v[0, 108, 110, 38, 18, 8, 18, 16, 2, 16, 38]

private def vertices168 : Vector code168.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code168.extra 1))⟩]

private def edges168 : List (code168.Vertex × code168.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code168.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code168.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code168.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code168.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code168.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code168.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code168.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code168.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code168.extra 3))⟩, Sum.inl 2)]

private def code169 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 0, 4].get⟩

private def adj169 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 7, 10], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [3, 9]]

private def witness169 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled169 : Vector Nat 11 := #v[0, 18, 43, 66, 8, 1, 8, 14, 2, 2, 14]

private def vertices169 : Vector code169.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code169.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code169.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code169.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code169.extra 3))⟩]

private def edges169 : List (code169.Vertex × code169.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code169.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code169.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code169.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code169.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code169.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code169.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code169.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code169.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code169.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code169.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code169.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code169.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[32, 276, 289, 546],
  [32, 277, 288, 546],
  [33, 274, 288, 548],
  [33, 274, 289, 547],
  [33, 275, 288, 547],
  [33, 275, 289, 546],
  [33, 276, 288, 546],
  [34, 274, 288, 547],
  [34, 275, 288, 546],
  [32, 275, 288, 549],
  [32, 275, 289, 548],
  [32, 275, 290, 547],
  [32, 276, 288, 548],
  [32, 276, 289, 547],
  [32, 277, 288, 547],
  [33, 275, 288, 548]]

macro "mostafaReplayOrbit3At154N16" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code154 adj154 witness154 scaled154 1 vertices154 edges154 [32, 276, 289, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code155 adj155 witness155 scaled155 2 vertices155 edges155 [32, 277, 288, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code156 adj156 witness156 scaled156 1 vertices156 edges156 [33, 274, 288, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code157 adj157 witness157 scaled157 2 vertices157 edges157 [33, 274, 289, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code158 adj158 witness158 scaled158 4 vertices158 edges158 [33, 275, 288, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code159 adj159 witness159 scaled159 2 vertices159 edges159 [33, 275, 289, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code160 adj160 witness160 scaled160 1 vertices160 edges160 [33, 276, 288, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code161 adj161 witness161 scaled161 2 vertices161 edges161 [34, 274, 288, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code162 adj162 witness162 scaled162 2 vertices162 edges162 [34, 275, 288, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code163 adj163 witness163 scaled163 4 vertices163 edges163 [32, 275, 288, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code164 adj164 witness164 scaled164 2 vertices164 edges164 [32, 275, 289, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code165 adj165 witness165 scaled165 4 vertices165 edges165 [32, 275, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code166 adj166 witness166 scaled166 1 vertices166 edges166 [32, 276, 288, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code167 adj167 witness167 scaled167 2 vertices167 edges167 [32, 276, 289, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code168 adj168 witness168 scaled168 4 vertices168 edges168 [32, 277, 288, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code169 adj169 witness169 scaled169 2 vertices169 edges169 [33, 275, 288, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At154N16
