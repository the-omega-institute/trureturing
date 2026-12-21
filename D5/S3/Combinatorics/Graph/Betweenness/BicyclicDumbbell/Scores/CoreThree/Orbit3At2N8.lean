/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At2N8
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
namespace Orbit3At2N8

private def code2 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 3, 4].get⟩

private def adj2 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 5, 6, 9], [1, 4], [3, 5], [2, 4], [2, 7], [6, 8], [7, 9], [2, 8]]

private def witness2 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled2 : Vector Nat 10 := #v[0, 13, 23, 2, 1, 5, 6, 1, 1, 6]

private def vertices2 : Vector code2.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code2.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code2.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code2.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code2.extra 3))⟩]

private def edges2 : List (code2.Vertex × code2.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code2.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code2.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code2.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code2.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code2.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code2.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code2.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code2.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code2.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code2.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code2.extra 3))⟩, Sum.inl 2)]

private def code3 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 4, 3].get⟩

private def adj3 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 6, 7, 9], [1, 4], [3, 5], [4, 6], [2, 5], [2, 8], [7, 9], [2, 8]]

private def witness3 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (5, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled3 : Vector Nat 10 := #v[0, 58, 88, 20, 10, 14, 28, 14, 2, 14]

private def vertices3 : Vector code3.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code3.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code3.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code3.extra 3))⟩]

private def edges3 : List (code3.Vertex × code3.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code3.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code3.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code3.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code3.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code3.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code3.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code3.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code3.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code3.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code3.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code3.extra 3))⟩, Sum.inl 2)]

private def code4 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 5, 2].get⟩

private def adj4 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2, 3], [1, 7, 8, 9], [1, 4], [3, 5], [4, 6], [5, 9], [2, 8], [2, 7], [2, 6]]

private def witness4 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled4 : Vector Nat 10 := #v[0, 15, 19, 7, 4, 3, 5, 0, 0, 8]

private def vertices4 : Vector code4.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code4.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code4.extra 2))⟩]

private def edges4 : List (code4.Vertex × code4.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code4.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code4.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code4.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code4.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code4.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code4.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code4.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code4.extra 3))⟩, Sum.inl 2)]

private def code5 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 1, 5].get⟩

private def adj5 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 4], [3, 4, 5, 9], [1, 2], [1, 2], [2, 6], [5, 7], [6, 8], [7, 9], [2, 8]]

private def witness5 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (5, 4), (4, 2), (3, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 4), (5, 4), (3, 2), (4, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled5 : Vector Nat 10 := #v[0, 34, 90, 24, 24, 32, 16, 8, 16, 32]

private def vertices5 : Vector code5.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code5.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code5.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code5.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code5.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code5.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code5.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code5.extra 3))⟩]

private def edges5 : List (code5.Vertex × code5.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code5.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code5.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code5.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code5.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code5.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code5.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code5.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code5.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code5.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code5.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code5.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code5.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code5.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code5.extra 3))⟩, Sum.inl 2)]

private def code6 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 2, 4].get⟩

private def adj6 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 4], [3, 5, 6, 9], [1, 2], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [2, 8]]

private def witness6 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled6 : Vector Nat 10 := #v[0, 9, 22, 10, 2, 5, 6, 1, 1, 6]

private def vertices6 : Vector code6.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code6.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code6.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code6.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code6.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code6.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code6.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code6.extra 3))⟩]

private def edges6 : List (code6.Vertex × code6.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code6.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code6.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code6.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code6.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code6.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code6.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code6.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code6.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code6.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code6.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code6.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code6.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code6.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code6.extra 3))⟩, Sum.inl 2)]

private def code7 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 3, 3].get⟩

private def adj7 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 4], [3, 6, 7, 9], [1, 2], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [2, 8]]

private def witness7 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (5, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled7 : Vector Nat 10 := #v[0, 46, 84, 44, 14, 16, 26, 14, 2, 14]

private def vertices7 : Vector code7.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code7.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code7.extra 3))⟩]

private def edges7 : List (code7.Vertex × code7.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code7.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code7.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code7.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code7.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code7.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code7.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code7.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inl 2)]

private def code8 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 4, 2].get⟩

private def adj8 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 4], [3, 7, 8, 9], [1, 2], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [2, 8]]

private def witness8 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled8 : Vector Nat 10 := #v[0, 13, 18, 11, 5, 4, 5, 7, 0, 0]

private def vertices8 : Vector code8.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code8.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code8.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code8.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code8.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code8.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code8.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code8.extra 3))⟩]

private def edges8 : List (code8.Vertex × code8.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code8.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code8.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code8.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code8.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code8.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code8.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code8.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code8.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code8.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code8.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code8.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code8.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code8.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code8.extra 3))⟩, Sum.inl 2)]

private def code9 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 2, 3].get⟩

private def adj9 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [4, 6, 7, 9], [1, 4], [2, 3], [1, 6], [2, 5], [2, 8], [7, 9], [2, 8]]

private def witness9 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 4), (5, 4), (2, 2), (4, 2), (3, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled9 : Vector Nat 10 := #v[0, 40, 82, 26, 34, 26, 34, 14, 2, 14]

private def vertices9 : Vector code9.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code9.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code9.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code9.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code9.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code9.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code9.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code9.extra 3))⟩]

private def edges9 : List (code9.Vertex × code9.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code9.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code9.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code9.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code9.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code9.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code9.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code9.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code9.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code9.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code9.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code9.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code9.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code9.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code9.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[16, 288, 291, 548],
  [16, 288, 292, 547],
  [16, 288, 293, 546],
  [16, 289, 289, 549],
  [16, 289, 290, 548],
  [16, 289, 291, 547],
  [16, 289, 292, 546],
  [16, 290, 290, 547]]

macro "mostafaReplayOrbit3At2N8" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code2 adj2 witness2 scaled2 1 vertices2 edges2 [16, 288, 291, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code3 adj3 witness3 scaled3 4 vertices3 edges3 [16, 288, 292, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code4 adj4 witness4 scaled4 1 vertices4 edges4 [16, 288, 293, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code5 adj5 witness5 scaled5 4 vertices5 edges5 [16, 289, 289, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code6 adj6 witness6 scaled6 1 vertices6 edges6 [16, 289, 290, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code7 adj7 witness7 scaled7 4 vertices7 edges7 [16, 289, 291, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code8 adj8 witness8 scaled8 1 vertices8 edges8 [16, 289, 292, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code9 adj9 witness9 scaled9 4 vertices9 edges9 [16, 290, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At2N8
