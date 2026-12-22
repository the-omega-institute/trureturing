/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At2N8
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
namespace Orbit5At2N8

private def code2 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 0, 0, 0, 2, 3].get⟩

private def adj2 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 4], [4, 5, 7], [2, 3, 6, 9], [3, 6], [4, 5], [3, 8], [7, 9], [4, 8]]

private def witness2 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 2), (4, 2), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled2 : Vector Nat 10 := #v[0, 0, 30, 19, 46, 2, 5, 4, 2, 10]

private def vertices2 : Vector code2.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code2.extra 5))⟩]

private def edges2 : List (code2.Vertex × code2.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code2.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code2.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code2.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code2.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code2.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code2.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code2.extra 5))⟩, Sum.inl 4)]

private def code3 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 0, 0, 1, 1, 3].get⟩

private def adj3 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 4], [5, 6, 7], [2, 5, 6, 9], [3, 4], [3, 4], [3, 8], [7, 9], [4, 8]]

private def witness3 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(1, 1), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 2), (4, 2), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 3), (5, 3), (4, 3), (1, 1), (3, 3), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 3), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled3 : Vector Nat 10 := #v[0, 0, 90, 37, 133, 22, 22, 14, 16, 38]

private def vertices3 : Vector code3.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code3.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code3.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code3.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code3.extra 5))⟩]

private def edges3 : List (code3.Vertex × code3.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code3.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code3.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code3.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code3.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code3.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code3.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code3.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code3.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code3.extra 5))⟩, Sum.inl 4)]

private def code4 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 0, 0, 1, 2, 2].get⟩

private def adj4 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 4], [5, 6, 8], [2, 5, 7, 9], [3, 4], [3, 7], [4, 6], [3, 9], [4, 8]]

private def witness4 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled4 : Vector Nat 10 := #v[0, 0, 30, 8, 44, 8, 3, 9, 3, 9]

private def vertices4 : Vector code4.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code4.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code4.extra 5))⟩]

private def edges4 : List (code4.Vertex × code4.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code4.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code4.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code4.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code4.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code4.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code4.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code4.extra 5))⟩, Sum.inl 4)]

private def code5 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 0, 1, 0, 2, 2].get⟩

private def adj5 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 5], [4, 6, 8], [3, 5, 7, 9], [2, 4], [3, 7], [4, 6], [3, 9], [4, 8]]

private def witness5 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(5, 2), (5, 2), (4, 2), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (3, 3)], #v[(4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(5, 2), (5, 2), (4, 2), (1, 1), (2, 2), (3, 2), (2, 1), (3, 3), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (3, 3), (2, 1), (1, 1), (0, 1)]]

private def scaled5 : Vector Nat 10 := #v[0, 0, 90, 44, 140, 108, 5, 17, 5, 17]

private def vertices5 : Vector code5.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code5.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code5.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code5.extra 5))⟩]

private def edges5 : List (code5.Vertex × code5.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code5.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code5.extra 2))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code5.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code5.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code5.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code5.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code5.extra 5))⟩, Sum.inl 4)]

private def code6 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 0, 1, 1, 1, 2].get⟩

private def adj6 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 5], [6, 7, 8], [5, 6, 7, 9], [2, 4], [3, 4], [3, 4], [3, 9], [4, 8]]

private def witness6 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (4, 1)], #v[(2, 1), (0, 1), (1, 1), (5, 2), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 2), (5, 2), (4, 2), (0, 1), (2, 2), (3, 2), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled6 : Vector Nat 10 := #v[0, 0, 30, 5, 45, 36, 5, 5, 2, 10]

private def vertices6 : Vector code6.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code6.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code6.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code6.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code6.extra 5))⟩]

private def edges6 : List (code6.Vertex × code6.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code6.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code6.extra 2))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code6.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code6.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code6.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code6.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code6.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code6.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code6.extra 5))⟩, Sum.inl 4)]

private def code7 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 0, 2, 1, 1, 1].get⟩

private def adj7 : Vector (List (Fin 10)) 10 := #v[[2], [2], [0, 1, 5], [7, 8, 9], [6, 7, 8, 9], [2, 6], [4, 5], [3, 4], [3, 4], [3, 4]]

private def witness7 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (2, 1), (1, 1), (6, 3), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1)], #v[(2, 1), (0, 1), (1, 1), (6, 3), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (1, 1), (0, 1), (5, 3), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1)], #v[(6, 3), (6, 3), (5, 3), (0, 1), (2, 3), (4, 3), (3, 3), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 3), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (4, 3), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 3), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1), (2, 2)], #v[(5, 1), (5, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (2, 2), (0, 1)]]

private def scaled7 : Vector Nat 10 := #v[0, 0, 90, 9, 129, 108, 120, 12, 12, 12]

private def vertices7 : Vector code7.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code7.extra 5))⟩]

private def edges7 : List (code7.Vertex × code7.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code7.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code7.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code7.extra 2))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code7.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code7.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code7.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code7.extra 5))⟩, Sum.inl 4)]

private def code8 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 1, 0, 0, 2, 2].get⟩

private def adj8 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 5], [1, 2], [5, 6, 8], [2, 4, 7, 9], [4, 7], [5, 6], [4, 9], [5, 8]]

private def witness8 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 2), (1, 1)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 3)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 2), (2, 1), (3, 3), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 2), (1, 1), (3, 3), (2, 1), (1, 1), (0, 1)]]

private def scaled8 : Vector Nat 10 := #v[0, 0, 120, 48, 44, 140, 5, 17, 5, 17]

private def vertices8 : Vector code8.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code8.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code8.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code8.extra 5))⟩]

private def edges8 : List (code8.Vertex × code8.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code8.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code8.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code8.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code8.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code8.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code8.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code8.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code8.extra 5))⟩, Sum.inl 4)]

private def code9 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 1, 0, 1, 1, 2].get⟩

private def adj9 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 5], [1, 2], [6, 7, 8], [2, 6, 7, 9], [4, 5], [4, 5], [4, 9], [5, 8]]

private def witness9 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (5, 2), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled9 : Vector Nat 10 := #v[0, 0, 40, 16, 5, 45, 5, 5, 2, 10]

private def vertices9 : Vector code9.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code9.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code9.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code9.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code9.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code9.extra 5))⟩]

private def edges9 : List (code9.Vertex × code9.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code9.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code9.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code9.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code9.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code9.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code9.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code9.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code9.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code9.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code9.extra 5))⟩, Sum.inl 4)]

def keys : List (List ℕ) := [[32, 288, 576, 832, 834, 835],
  [32, 288, 576, 833, 833, 835],
  [32, 288, 576, 833, 834, 834],
  [32, 288, 577, 832, 834, 834],
  [32, 288, 577, 833, 833, 834],
  [32, 288, 578, 833, 833, 833],
  [32, 289, 576, 832, 834, 834],
  [32, 289, 576, 833, 833, 834]]

macro "mostafaReplayOrbit5At2N8" : term =>
  `(show MostafaFinal.ScoresOn 5 keys from
      MostafaFourCore.scoresOn_cons_of_compact code2 adj2 witness2 scaled2 2 vertices2 edges2 [32, 288, 576, 832, 834, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code3 adj3 witness3 scaled3 6 vertices3 edges3 [32, 288, 576, 833, 833, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code4 adj4 witness4 scaled4 2 vertices4 edges4 [32, 288, 576, 833, 834, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code5 adj5 witness5 scaled5 6 vertices5 edges5 [32, 288, 577, 832, 834, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code6 adj6 witness6 scaled6 2 vertices6 edges6 [32, 288, 577, 833, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code7 adj7 witness7 scaled7 6 vertices7 edges7 [32, 288, 578, 833, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code8 adj8 witness8 scaled8 6 vertices8 edges8 [32, 289, 576, 832, 834, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code9 adj9 witness9 scaled9 2 vertices9 edges9 [32, 289, 576, 833, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 5))

end Orbit5At2N8
