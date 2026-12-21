/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At106N16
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
namespace Orbit5At106N16

private def code106 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 0, 1, 0, 1, 1].get⟩

private def adj106 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 4], [3, 6, 7], [7, 8, 9], [2, 4, 8, 9], [4, 5], [5, 6], [5, 6]]

private def witness106 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled106 : Vector Nat 10 := #v[0, 16, 0, 28, 40, 5, 33, 8, 2, 2]

private def vertices106 : Vector code106.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code106.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code106.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code106.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩]

private def edges106 : List (code106.Vertex × code106.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code106.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code106.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code106.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code106.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code106.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code106.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code106.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code106.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code106.extra 5))⟩, Sum.inl 4)]

private def code107 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 1, 0, 0, 0, 2].get⟩

private def adj107 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 4], [3, 6, 7], [2, 7], [4, 7, 8], [4, 5, 6, 9], [6, 9], [7, 8]]

private def witness107 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1)]]

private def scaled107 : Vector Nat 10 := #v[0, 16, 0, 28, 36, 16, 11, 37, 1, 3]

private def vertices107 : Vector code107.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code107.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code107.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code107.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code107.extra 5))⟩]

private def edges107 : List (code107.Vertex × code107.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code107.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code107.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code107.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code107.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code107.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code107.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code107.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code107.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code107.extra 5))⟩, Sum.inl 4)]

private def code108 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 1, 0, 0, 1, 1].get⟩

private def adj108 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 4], [3, 6, 7], [2, 7], [4, 8, 9], [4, 5, 8, 9], [6, 7], [6, 7]]

private def witness108 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (4, 1), (5, 2), (5, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (3, 1), (1, 1), (4, 3), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 2)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 3), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (1, 1), (3, 3), (0, 1), (2, 3), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 3), (0, 1), (1, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 2), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 1), (3, 2), (2, 2), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1)]]

private def scaled108 : Vector Nat 10 := #v[0, 48, 0, 84, 114, 48, 27, 111, 6, 6]

private def vertices108 : Vector code108.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code108.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code108.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code108.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code108.extra 5))⟩]

private def edges108 : List (code108.Vertex × code108.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code108.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code108.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code108.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code108.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code108.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code108.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code108.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code108.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code108.extra 5))⟩, Sum.inl 4)]

private def code109 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[3, 0, 0, 0, 0, 2].get⟩

private def adj109 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 7], [5, 6, 7], [4, 6, 8], [2, 4, 5, 9], [3, 4], [5, 9], [6, 8]]

private def witness109 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (4, 1), (5, 1), (5, 1), (3, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 2), (4, 1), (2, 1), (1, 1), (2, 2), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled109 : Vector Nat 10 := #v[0, 16, 0, 28, 40, 12, 27, 36, 1, 2]

private def vertices109 : Vector code109.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code109.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code109.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code109.extra 0))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code109.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code109.extra 5))⟩]

private def edges109 : List (code109.Vertex × code109.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code109.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code109.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code109.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code109.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code109.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code109.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code109.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code109.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code109.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code109.extra 5))⟩, Sum.inl 4)]

private def code110 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[3, 0, 0, 0, 1, 1].get⟩

private def adj110 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 7], [5, 6, 7], [4, 8, 9], [2, 4, 8, 9], [3, 4], [5, 6], [5, 6]]

private def witness110 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (4, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 3), (1, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(5, 1), (4, 1), (3, 3), (3, 1), (1, 1), (0, 1), (2, 3), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 3), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (2, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (2, 2), (1, 1), (1, 1), (3, 2), (2, 2), (0, 1)]]

private def scaled110 : Vector Nat 10 := #v[0, 48, 0, 84, 124, 33, 81, 108, 4, 4]

private def vertices110 : Vector code110.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code110.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code110.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code110.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code110.extra 5))⟩]

private def edges110 : List (code110.Vertex × code110.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code110.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code110.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code110.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code110.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code110.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code110.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code110.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code110.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code110.extra 5))⟩, Sum.inl 4)]

private def code111 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 4, 4, 3, 4].get, #v[0, 0, 0, 2, 3, 0].get⟩

private def adj111 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 4, 5], [4, 7, 9], [1, 2, 3, 6], [2, 6], [4, 5], [3, 8], [7, 9], [3, 8]]

private def witness111 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(3, 2), (2, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (4, 2), (2, 2), (3, 2), (5, 4), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled111 : Vector Nat 10 := #v[0, 0, 44, 74, 100, 4, 12, 14, 2, 14]

private def vertices111 : Vector code111.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩]

private def edges111 : List (code111.Vertex × code111.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code111.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code111.extra 4))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4)]

private def code112 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 4, 4, 3, 4].get, #v[0, 0, 1, 1, 3, 0].get⟩

private def adj112 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 5, 6], [4, 7, 9], [1, 3, 5, 6], [2, 4], [2, 4], [3, 8], [7, 9], [3, 8]]

private def witness112 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(4, 2), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (3, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(4, 2), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 2), (1, 1), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 4), (4, 2), (5, 4), (2, 2), (3, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled112 : Vector Nat 10 := #v[0, 0, 34, 74, 98, 24, 24, 14, 2, 14]

private def vertices112 : Vector code112.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩]

private def edges112 : List (code112.Vertex × code112.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code112.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code112.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code112.extra 4))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4)]

private def code113 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[4, 4, 2, 3, 4, 4].get, #v[0, 0, 3, 0, 0, 2].get⟩

private def adj113 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 5, 7], [2, 4, 8], [0, 1, 3, 9], [2, 6], [5, 7], [2, 6], [3, 9], [4, 8]]

private def witness113 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 2), (2, 1)], #v[(2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(1, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 2), (1, 1)], #v[(4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 2)], #v[(5, 2), (5, 2), (2, 2), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 4)], #v[(4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 2)], #v[(3, 2), (3, 2), (2, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (3, 2), (2, 2), (1, 1), (4, 2), (5, 4), (4, 2), (1, 1), (0, 1)]]

private def scaled113 : Vector Nat 10 := #v[0, 0, 74, 86, 70, 14, 2, 14, 10, 6]

private def vertices113 : Vector code113.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code113.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code113.extra 5))⟩]

private def edges113 : List (code113.Vertex × code113.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code113.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code113.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code113.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code113.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code113.extra 5))⟩, Sum.inl 4)]

private def code114 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[4, 4, 2, 3, 4, 4].get, #v[0, 0, 3, 0, 1, 1].get⟩

private def adj114 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 5, 7], [2, 8, 9], [0, 1, 8, 9], [2, 6], [5, 7], [2, 6], [3, 4], [3, 4]]

private def witness114 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (4, 2), (3, 2), (1, 1), (5, 2), (6, 4), (5, 2), (2, 1), (2, 1)], #v[(2, 1), (0, 1), (4, 2), (3, 2), (1, 1), (5, 2), (6, 4), (5, 2), (2, 1), (2, 1)], #v[(4, 2), (4, 2), (0, 1), (1, 1), (3, 2), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(3, 2), (3, 2), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(1, 1), (1, 1), (3, 2), (2, 2), (0, 1), (4, 2), (5, 4), (4, 2), (1, 1), (1, 1)], #v[(5, 2), (5, 2), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 2), (3, 1), (3, 1)], #v[(6, 4), (6, 4), (2, 2), (3, 2), (5, 4), (1, 1), (0, 1), (1, 1), (4, 2), (4, 2)], #v[(5, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 2), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (2, 2)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 2), (0, 1)]]

private def scaled114 : Vector Nat 10 := #v[0, 0, 74, 82, 62, 14, 2, 14, 30, 30]

private def vertices114 : Vector code114.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code114.extra 5))⟩]

private def edges114 : List (code114.Vertex × code114.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code114.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code114.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code114.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code114.extra 5))⟩, Sum.inl 4)]

private def code115 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 2, 0, 3].get⟩

private def adj115 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 4, 5], [2, 6, 7], [0, 1, 2, 9], [2, 6], [3, 5], [3, 8], [7, 9], [4, 8]]

private def witness115 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(1, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (1, 1), (3, 2), (4, 3), (3, 1)], #v[(4, 2), (4, 2), (2, 2), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 2), (4, 2), (2, 1), (1, 1), (3, 2), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (3, 2), (2, 1), (2, 1), (4, 3), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 3), (2, 1), (1, 1), (0, 1)]]

private def scaled115 : Vector Nat 10 := #v[0, 0, 86, 56, 114, 14, 8, 24, 20, 32]

private def vertices115 : Vector code115.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code115.extra 5))⟩]

private def edges115 : List (code115.Vertex × code115.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code115.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code115.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code115.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code115.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code115.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code115.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code115.extra 5))⟩, Sum.inl 4)]

private def code116 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 2, 1, 2].get⟩

private def adj116 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 5, 7], [2, 6, 8], [0, 1, 7, 9], [2, 6], [3, 5], [2, 4], [3, 9], [4, 8]]

private def witness116 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (3, 1), (4, 2), (1, 1), (4, 1), (5, 3), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (4, 1), (5, 3), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (4, 2), (1, 1), (0, 1), (3, 2), (2, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (4, 1), (1, 1), (2, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 3)], #v[(5, 3), (5, 3), (2, 2), (1, 1), (4, 3), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled116 : Vector Nat 10 := #v[0, 0, 70, 52, 104, 12, 8, 62, 34, 36]

private def vertices116 : Vector code116.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code116.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code116.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code116.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code116.extra 5))⟩]

private def edges116 : List (code116.Vertex × code116.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code116.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code116.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code116.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code116.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code116.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code116.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code116.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code116.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code116.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code116.extra 5))⟩, Sum.inl 4)]

private def code117 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 3, 0, 2].get⟩

private def adj117 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 4, 5], [2, 7, 8], [0, 1, 2, 9], [2, 6], [5, 7], [3, 6], [3, 9], [4, 8]]

private def witness117 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(1, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2)], #v[(4, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]

private def scaled117 : Vector Nat 10 := #v[0, 0, 31, 19, 35, 9, 2, 5, 5, 6]

private def vertices117 : Vector code117.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code117.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code117.extra 5))⟩]

private def edges117 : List (code117.Vertex × code117.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code117.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code117.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code117.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code117.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code117.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code117.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code117.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code117.extra 5))⟩, Sum.inl 4)]

private def code118 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 3, 1, 1].get⟩

private def adj118 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 5, 8], [2, 7, 9], [0, 1, 8, 9], [2, 6], [5, 7], [3, 6], [2, 4], [3, 4]]

private def witness118 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1)], #v[(2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1)], #v[(4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 2), (5, 2), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled118 : Vector Nat 10 := #v[0, 0, 21, 21, 32, 7, 2, 7, 15, 15]

private def vertices118 : Vector code118.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code118.extra 5))⟩]

private def edges118 : List (code118.Vertex × code118.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code118.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code118.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code118.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code118.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code118.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code118.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code118.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code118.extra 5))⟩, Sum.inl 4)]

private def code119 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 4, 0, 1].get⟩

private def adj119 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 4, 5], [2, 8, 9], [0, 1, 2, 9], [2, 6], [5, 7], [6, 8], [3, 7], [3, 4]]

private def witness119 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 2)], #v[(3, 2), (3, 2), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(1, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 3), (3, 2), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 2)], #v[(4, 1), (4, 1), (2, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 3)], #v[(5, 3), (5, 3), (3, 2), (2, 1), (4, 3), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 2), (4, 2), (2, 1), (1, 1), (3, 2), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(2, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (0, 1)]]

private def scaled119 : Vector Nat 10 := #v[0, 0, 88, 64, 98, 40, 18, 14, 32, 24]

private def vertices119 : Vector code119.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code119.extra 5))⟩]

private def edges119 : List (code119.Vertex × code119.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code119.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code119.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code119.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code119.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code119.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code119.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code119.extra 5))⟩, Sum.inl 4)]

private def code120 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 5, 0, 0].get⟩

private def adj120 : Vector (List (Fin 10)) 10 := #v[[4], [4], [3, 4, 5], [2, 4, 9], [0, 1, 2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8]]

private def witness120 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (5, 2), (3, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled120 : Vector Nat 10 := #v[0, 0, 21, 21, 30, 15, 9, 6, 9, 15]

private def vertices120 : Vector code120.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code120.extra 3))⟩]

private def edges120 : List (code120.Vertex × code120.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code120.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code120.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

private def code121 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 1, 0, 3].get⟩

private def adj121 : Vector (List (Fin 10)) 10 := #v[[4], [4], [4, 5, 6], [5, 6, 7], [0, 1, 2, 9], [2, 3], [2, 3], [3, 8], [7, 9], [4, 8]]

private def witness121 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (2, 1), (4, 2), (1, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (2, 1), (4, 2), (1, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1)], #v[(4, 2), (4, 2), (2, 2), (0, 1), (3, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1)], #v[(1, 1), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled121 : Vector Nat 10 := #v[0, 0, 23, 11, 38, 5, 5, 8, 10, 14]

private def vertices121 : Vector code121.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code121.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code121.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code121.extra 5))⟩]

private def edges121 : List (code121.Vertex × code121.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code121.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code121.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code121.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code121.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code121.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code121.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code121.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code121.extra 5))⟩, Sum.inl 4)]

def keys : List (List ℕ) := [[34, 320, 561, 576, 833, 833],
  [34, 321, 560, 576, 832, 834],
  [34, 321, 560, 576, 833, 833],
  [35, 320, 560, 576, 832, 834],
  [35, 320, 560, 576, 833, 833],
  [32, 320, 576, 578, 819, 832],
  [32, 320, 577, 577, 819, 832],
  [64, 320, 547, 560, 832, 834],
  [64, 320, 547, 560, 833, 833],
  [64, 320, 560, 562, 576, 835],
  [64, 320, 560, 562, 577, 834],
  [64, 320, 560, 563, 576, 834],
  [64, 320, 560, 563, 577, 833],
  [64, 320, 560, 564, 576, 833],
  [64, 320, 560, 565, 576, 832],
  [64, 320, 561, 561, 576, 835]]

macro "mostafaReplayOrbit5At106N16" : term =>
  `(show MostafaFinal.ScoresOn 5 keys from
      MostafaFourCore.scoresOn_cons_of_compact code106 adj106 witness106 scaled106 2 vertices106 edges106 [34, 320, 561, 576, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code107 adj107 witness107 scaled107 2 vertices107 edges107 [34, 321, 560, 576, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code108 adj108 witness108 scaled108 6 vertices108 edges108 [34, 321, 560, 576, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code109 adj109 witness109 scaled109 2 vertices109 edges109 [35, 320, 560, 576, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code110 adj110 witness110 scaled110 6 vertices110 edges110 [35, 320, 560, 576, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code111 adj111 witness111 scaled111 4 vertices111 edges111 [32, 320, 576, 578, 819, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code112 adj112 witness112 scaled112 4 vertices112 edges112 [32, 320, 577, 577, 819, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code113 adj113 witness113 scaled113 4 vertices113 edges113 [64, 320, 547, 560, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code114 adj114 witness114 scaled114 4 vertices114 edges114 [64, 320, 547, 560, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code115 adj115 witness115 scaled115 6 vertices115 edges115 [64, 320, 560, 562, 576, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code116 adj116 witness116 scaled116 6 vertices116 edges116 [64, 320, 560, 562, 577, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code117 adj117 witness117 scaled117 2 vertices117 edges117 [64, 320, 560, 563, 576, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code118 adj118 witness118 scaled118 2 vertices118 edges118 [64, 320, 560, 563, 577, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code119 adj119 witness119 scaled119 6 vertices119 edges119 [64, 320, 560, 564, 576, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code120 adj120 witness120 scaled120 2 vertices120 edges120 [64, 320, 560, 565, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code121 adj121 witness121 scaled121 2 vertices121 edges121 [64, 320, 561, 561, 576, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 5))

end Orbit5At106N16
