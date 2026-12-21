/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At74N16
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
namespace Orbit5At74N16

private def code74 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 2, 0, 1, 0, 2].get⟩

private def adj74 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 7], [1, 5], [2, 6, 8], [3, 6], [4, 5, 7, 9], [2, 6], [4, 9], [6, 8]]

private def witness74 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (2, 1), (4, 2), (3, 2), (2, 1), (3, 1), (4, 3)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (1, 1), (3, 2), (2, 2), (1, 1), (2, 1), (3, 3)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (3, 3), (0, 1), (1, 1)], #v[(4, 3), (4, 1), (3, 3), (3, 1), (2, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled74 : Vector Nat 10 := #v[0, 0, 53, 48, 60, 84, 132, 28, 7, 14]

private def vertices74 : Vector code74.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code74.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code74.extra 1))⟩, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code74.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code74.extra 5))⟩]

private def edges74 : List (code74.Vertex × code74.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code74.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code74.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code74.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code74.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code74.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code74.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code74.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code74.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code74.extra 5))⟩, Sum.inl 4)]

private def code75 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 2, 0, 1, 1, 1].get⟩

private def adj75 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 7], [1, 5], [2, 8, 9], [3, 6], [5, 7, 8, 9], [2, 6], [4, 6], [4, 6]]

private def witness75 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (0, 1), (3, 2), (2, 2), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled75 : Vector Nat 10 := #v[0, 0, 18, 16, 9, 28, 41, 16, 4, 4]

private def vertices75 : Vector code75.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code75.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code75.extra 1))⟩, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code75.extra 5))⟩]

private def edges75 : List (code75.Vertex × code75.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code75.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code75.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code75.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code75.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code75.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code75.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code75.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code75.extra 5))⟩, Sum.inl 4)]

private def code76 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 2, 1, 0, 0, 2].get⟩

private def adj76 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [6, 7, 8], [3, 6], [2, 4, 5, 9], [2, 4], [4, 9], [6, 8]]

private def witness76 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (4, 3), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (5, 2), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (3, 3), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 2), (3, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 2), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (2, 1), (3, 3)], #v[(4, 3), (5, 2), (3, 3), (4, 2), (1, 1), (3, 2), (2, 2), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 2), (2, 1), (1, 1), (3, 3), (1, 1), (0, 1)]]

private def scaled76 : Vector Nat 10 := #v[0, 0, 62, 48, 42, 84, 141, 10, 5, 16]

private def vertices76 : Vector code76.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code76.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code76.extra 1))⟩, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code76.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code76.extra 5))⟩]

private def edges76 : List (code76.Vertex × code76.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code76.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code76.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code76.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code76.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code76.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code76.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code76.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code76.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code76.extra 5))⟩, Sum.inl 4)]

private def code77 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 2, 1, 0, 1, 1].get⟩

private def adj77 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [7, 8, 9], [3, 6], [2, 5, 8, 9], [2, 4], [4, 6], [4, 6]]

private def witness77 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (5, 2), (2, 1), (3, 1), (5, 1), (4, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (4, 2), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled77 : Vector Nat 10 := #v[0, 0, 24, 16, 5, 28, 45, 4, 4, 4]

private def vertices77 : Vector code77.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code77.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code77.extra 1))⟩, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code77.extra 5))⟩]

private def edges77 : List (code77.Vertex × code77.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code77.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code77.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code77.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code77.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code77.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code77.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code77.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code77.extra 5))⟩, Sum.inl 4)]

private def code78 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 3, 0, 0, 0, 2].get⟩

private def adj78 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 6, 8], [3, 7], [2, 4, 7, 9], [5, 6], [4, 9], [6, 8]]

private def witness78 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 2), (5, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (6, 2), (2, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled78 : Vector Nat 10 := #v[0, 0, 16, 16, 9, 28, 45, 36, 1, 5]

private def vertices78 : Vector code78.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inl 4, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code78.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code78.extra 5))⟩]

private def edges78 : List (code78.Vertex × code78.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code78.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code78.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code78.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code78.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code78.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code78.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code78.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code78.extra 5))⟩, Sum.inl 4)]

private def code79 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 3, 0, 0, 1, 1].get⟩

private def adj79 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 8, 9], [3, 7], [2, 7, 8, 9], [5, 6], [4, 6], [4, 6]]

private def witness79 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 2), (3, 2)], #v[(6, 1), (0, 1), (5, 1), (1, 1), (6, 3), (2, 1), (4, 1), (3, 1), (5, 1), (5, 1)], #v[(1, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 2), (2, 2)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (5, 3), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(2, 1), (6, 3), (1, 1), (5, 3), (0, 1), (4, 3), (2, 3), (3, 3), (1, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (4, 3), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 3), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 3), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 2), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 2), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled79 : Vector Nat 10 := #v[0, 0, 58, 48, 15, 84, 135, 108, 10, 10]

private def vertices79 : Vector code79.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code79.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code79.extra 1))⟩, Sum.inl 4, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code79.extra 1))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code79.extra 5))⟩]

private def edges79 : List (code79.Vertex × code79.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code79.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code79.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code79.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code79.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code79.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code79.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code79.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code79.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code79.extra 5))⟩, Sum.inl 4)]

private def code80 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 0, 0, 0, 4].get⟩

private def adj80 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 4, 5], [3, 5, 6], [2, 3, 4, 9], [4, 7], [6, 8], [7, 9], [5, 8]]

private def witness80 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled80 : Vector Nat 10 := #v[0, 16, 0, 28, 19, 32, 11, 4, 5, 13]

private def vertices80 : Vector code80.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code80.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code80.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code80.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code80.extra 5))⟩]

private def edges80 : List (code80.Vertex × code80.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code80.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code80.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code80.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code80.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code80.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code80.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code80.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code80.extra 5))⟩), (Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code80.extra 5))⟩, Sum.inl 4)]

private def code81 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 0, 0, 1, 3].get⟩

private def adj81 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 4, 5], [3, 6, 7], [2, 3, 6, 9], [4, 5], [4, 8], [7, 9], [5, 8]]

private def witness81 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (1, 1), (3, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 3), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled81 : Vector Nat 10 := #v[0, 48, 0, 96, 53, 97, 12, 20, 12, 28]

private def vertices81 : Vector code81.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code81.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code81.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code81.extra 5))⟩]

private def edges81 : List (code81.Vertex × code81.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code81.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code81.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code81.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code81.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code81.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code81.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code81.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code81.extra 5))⟩, Sum.inl 4)]

private def code82 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 0, 0, 2, 2].get⟩

private def adj82 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 4, 5], [3, 6, 8], [2, 3, 7, 9], [4, 7], [5, 6], [4, 9], [5, 8]]

private def witness82 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled82 : Vector Nat 10 := #v[0, 16, 0, 32, 16, 32, 3, 5, 3, 5]

private def vertices82 : Vector code82.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code82.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code82.extra 5))⟩]

private def edges82 : List (code82.Vertex × code82.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code82.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code82.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code82.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code82.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code82.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code82.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code82.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code82.extra 5))⟩, Sum.inl 4)]

private def code83 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 0, 1, 0, 3].get⟩

private def adj83 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 4, 6], [3, 5, 7], [2, 4, 6, 9], [3, 5], [4, 8], [7, 9], [5, 8]]

private def witness83 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 2), (4, 2), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled83 : Vector Nat 10 := #v[0, 16, 0, 30, 27, 30, 9, 8, 2, 6]

private def vertices83 : Vector code83.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code83.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code83.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code83.extra 5))⟩]

private def edges83 : List (code83.Vertex × code83.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code83.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code83.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code83.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code83.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code83.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code83.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code83.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code83.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code83.extra 5))⟩, Sum.inl 4)]

private def code84 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 0, 1, 1, 2].get⟩

private def adj84 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 4, 6], [3, 7, 8], [2, 6, 7, 9], [3, 5], [4, 5], [4, 9], [5, 8]]

private def witness84 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled84 : Vector Nat 10 := #v[0, 16, 0, 31, 18, 26, 15, 4, 5, 5]

private def vertices84 : Vector code84.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code84.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code84.extra 5))⟩]

private def edges84 : List (code84.Vertex × code84.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code84.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code84.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code84.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code84.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code84.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code84.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code84.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code84.extra 5))⟩, Sum.inl 4)]

private def code85 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 0, 2, 0, 2].get⟩

private def adj85 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 4, 6], [3, 5, 8], [2, 4, 7, 9], [3, 7], [5, 6], [4, 9], [5, 8]]

private def witness85 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 2), (3, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled85 : Vector Nat 10 := #v[0, 16, 0, 32, 29, 28, 6, 6, 4, 3]

private def vertices85 : Vector code85.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code85.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code85.extra 5))⟩]

private def edges85 : List (code85.Vertex × code85.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code85.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code85.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code85.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code85.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code85.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code85.extra 5))⟩, Sum.inl 4)]

private def code86 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 0, 2, 1, 1].get⟩

private def adj86 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 4, 6], [3, 8, 9], [2, 7, 8, 9], [3, 7], [5, 6], [4, 5], [4, 5]]

private def witness86 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 3), (2, 1), (3, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (5, 3), (1, 1), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(6, 3), (5, 3), (0, 1), (4, 3), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 3), (0, 1), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (2, 2), (2, 1), (3, 3), (1, 1), (1, 1)], #v[(5, 3), (4, 3), (1, 1), (3, 3), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 3), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2), (0, 1)]]

private def scaled86 : Vector Nat 10 := #v[0, 48, 0, 98, 69, 73, 32, 30, 20, 20]

private def vertices86 : Vector code86.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code86.extra 5))⟩]

private def edges86 : List (code86.Vertex × code86.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code86.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code86.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code86.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code86.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code86.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code86.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code86.extra 5))⟩, Sum.inl 4)]

private def code87 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 1, 0, 0, 3].get⟩

private def adj87 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 5, 6], [5, 6, 7], [2, 3, 4, 9], [3, 4], [4, 8], [7, 9], [5, 8]]

private def witness87 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled87 : Vector Nat 10 := #v[0, 16, 0, 31, 17, 38, 6, 4, 2, 10]

private def vertices87 : Vector code87.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code87.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code87.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code87.extra 5))⟩]

private def edges87 : List (code87.Vertex × code87.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code87.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code87.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code87.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code87.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code87.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code87.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code87.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code87.extra 5))⟩, Sum.inl 4)]

private def code88 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 1, 0, 1, 2].get⟩

private def adj88 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 5, 6], [6, 7, 8], [2, 3, 7, 9], [3, 4], [4, 5], [4, 9], [5, 8]]

private def witness88 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled88 : Vector Nat 10 := #v[0, 16, 0, 33, 10, 34, 9, 4, 3, 7]

private def vertices88 : Vector code88.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code88.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code88.extra 5))⟩]

private def edges88 : List (code88.Vertex × code88.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code88.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code88.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code88.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code88.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code88.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code88.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code88.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code88.extra 5))⟩, Sum.inl 4)]

private def code89 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 1, 1, 0, 2].get⟩

private def adj89 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 6, 7], [5, 6, 8], [2, 4, 7, 9], [3, 4], [3, 5], [4, 9], [5, 8]]

private def witness89 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (2, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled89 : Vector Nat 10 := #v[0, 16, 0, 30, 17, 30, 12, 18, 2, 3]

private def vertices89 : Vector code89.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code89.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code89.extra 5))⟩]

private def edges89 : List (code89.Vertex × code89.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code89.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code89.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code89.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code89.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code89.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code89.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code89.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code89.extra 5))⟩, Sum.inl 4)]

def keys : List (List ℕ) := [[32, 322, 560, 577, 832, 834],
  [32, 322, 560, 577, 833, 833],
  [32, 322, 561, 576, 832, 834],
  [32, 322, 561, 576, 833, 833],
  [32, 323, 560, 576, 832, 834],
  [32, 323, 560, 576, 833, 833],
  [33, 320, 560, 576, 832, 836],
  [33, 320, 560, 576, 833, 835],
  [33, 320, 560, 576, 834, 834],
  [33, 320, 560, 577, 832, 835],
  [33, 320, 560, 577, 833, 834],
  [33, 320, 560, 578, 832, 834],
  [33, 320, 560, 578, 833, 833],
  [33, 320, 561, 576, 832, 835],
  [33, 320, 561, 576, 833, 834],
  [33, 320, 561, 577, 832, 834]]

macro "mostafaReplayOrbit5At74N16" : term =>
  `(show MostafaFinal.ScoresOn 5 keys from
      MostafaFourCore.scoresOn_cons_of_compact code74 adj74 witness74 scaled74 6 vertices74 edges74 [32, 322, 560, 577, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code75 adj75 witness75 scaled75 2 vertices75 edges75 [32, 322, 560, 577, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code76 adj76 witness76 scaled76 6 vertices76 edges76 [32, 322, 561, 576, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code77 adj77 witness77 scaled77 2 vertices77 edges77 [32, 322, 561, 576, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code78 adj78 witness78 scaled78 2 vertices78 edges78 [32, 323, 560, 576, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code79 adj79 witness79 scaled79 6 vertices79 edges79 [32, 323, 560, 576, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code80 adj80 witness80 scaled80 2 vertices80 edges80 [33, 320, 560, 576, 832, 836]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code81 adj81 witness81 scaled81 6 vertices81 edges81 [33, 320, 560, 576, 833, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code82 adj82 witness82 scaled82 2 vertices82 edges82 [33, 320, 560, 576, 834, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code83 adj83 witness83 scaled83 2 vertices83 edges83 [33, 320, 560, 577, 832, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code84 adj84 witness84 scaled84 2 vertices84 edges84 [33, 320, 560, 577, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code85 adj85 witness85 scaled85 2 vertices85 edges85 [33, 320, 560, 578, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code86 adj86 witness86 scaled86 6 vertices86 edges86 [33, 320, 560, 578, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code87 adj87 witness87 scaled87 2 vertices87 edges87 [33, 320, 561, 576, 832, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code88 adj88 witness88 scaled88 2 vertices88 edges88 [33, 320, 561, 576, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code89 adj89 witness89 scaled89 2 vertices89 edges89 [33, 320, 561, 577, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 5))

end Orbit5At74N16
