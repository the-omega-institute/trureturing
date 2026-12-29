/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At250N16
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
namespace Orbit3At250N16

private def code250 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[5, 0, 1, 1].get⟩

private def adj250 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 6, 8, 9], [3, 7], [2, 4], [5, 9], [2, 4], [4, 7]]

private def witness250 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (7, 1), (5, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled250 : Vector Nat 10 := #v[0, 16, 1, 28, 37, 36, 0, 40, 0, 40]

private def vertices250 : Vector code250.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code250.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code250.extra 0))⟩]

private def edges250 : List (code250.Vertex × code250.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code250.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code250.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code250.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code250.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code250.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code250.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code250.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code250.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code250.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code250.extra 3))⟩, Sum.inl 2)]

private def code251 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 1, 7].get⟩

private def adj251 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 4], [0, 1, 3, 10], [1, 2], [1, 5], [4, 6], [5, 7], [6, 8], [7, 9], [8, 10], [2, 9]]

private def witness251 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled251 : Vector Nat 11 := #v[0, 25, 37, 0, 21, 17, 13, 12, 15, 19, 23]

private def vertices251 : Vector code251.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code251.extra 3))⟩]

private def edges251 : List (code251.Vertex × code251.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code251.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code251.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code251.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code251.extra 3))⟩, Sum.inl 2)]

private def code252 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 2, 6].get⟩

private def adj252 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 5], [0, 1, 4, 10], [1, 4], [2, 3], [1, 6], [5, 7], [6, 8], [7, 9], [8, 10], [2, 9]]

private def witness252 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (3, 1), (4, 2), (4, 1), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 2), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled252 : Vector Nat 11 := #v[0, 92, 128, 11, 14, 60, 42, 29, 32, 48, 66]

private def vertices252 : Vector code252.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code252.extra 3))⟩]

private def edges252 : List (code252.Vertex × code252.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code252.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code252.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code252.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code252.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code252.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code252.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code252.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code252.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code252.extra 3))⟩, Sum.inl 2)]

private def code253 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 3, 5].get⟩

private def adj253 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 6], [0, 1, 5, 10], [1, 4], [3, 5], [2, 4], [1, 7], [6, 8], [7, 9], [8, 10], [2, 9]]

private def witness253 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled253 : Vector Nat 11 := #v[0, 33, 45, 7, 2, 9, 17, 9, 6, 11, 19]

private def vertices253 : Vector code253.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code253.extra 3))⟩]

private def edges253 : List (code253.Vertex × code253.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code253.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code253.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code253.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code253.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code253.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code253.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code253.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code253.extra 3))⟩, Sum.inl 2)]

private def code254 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 0, 4, 4].get⟩

private def adj254 : Vector (List (Fin 11)) 11 := #v[[2], [2, 3, 7], [0, 1, 6, 10], [1, 4], [3, 5], [4, 6], [2, 5], [1, 8], [7, 9], [8, 10], [2, 9]]

private def witness254 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (2, 1), (3, 2), (3, 1), (4, 1), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 2), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled254 : Vector Nat 11 := #v[0, 104, 140, 39, 17, 20, 45, 39, 17, 20, 45]

private def vertices254 : Vector code254.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code254.extra 3))⟩]

private def edges254 : List (code254.Vertex × code254.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code254.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code254.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code254.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code254.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code254.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code254.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code254.extra 3))⟩, Sum.inl 2)]

private def code255 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 1, 6].get⟩

private def adj255 : Vector (List (Fin 11)) 11 := #v[[2], [3, 4, 5], [0, 3, 4, 10], [1, 2], [1, 2], [1, 6], [5, 7], [6, 8], [7, 9], [8, 10], [2, 9]]

private def witness255 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled255 : Vector Nat 11 := #v[0, 23, 37, 9, 9, 18, 14, 12, 14, 18, 22]

private def vertices255 : Vector code255.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code255.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code255.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code255.extra 3))⟩]

private def edges255 : List (code255.Vertex × code255.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code255.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code255.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code255.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code255.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code255.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code255.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code255.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code255.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code255.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code255.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code255.extra 3))⟩, Sum.inl 2)]

private def code256 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 2, 5].get⟩

private def adj256 : Vector (List (Fin 11)) 11 := #v[[2], [3, 4, 6], [0, 3, 5, 10], [1, 2], [1, 5], [2, 4], [1, 7], [6, 8], [7, 9], [8, 10], [2, 9]]

private def witness256 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled256 : Vector Nat 11 := #v[0, 24, 39, 14, 6, 8, 16, 11, 10, 14, 20]

private def vertices256 : Vector code256.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code256.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code256.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code256.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code256.extra 3))⟩]

private def edges256 : List (code256.Vertex × code256.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code256.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code256.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code256.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code256.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code256.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code256.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code256.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code256.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code256.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code256.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code256.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code256.extra 3))⟩, Sum.inl 2)]

private def code257 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 1, 3, 4].get⟩

private def adj257 : Vector (List (Fin 11)) 11 := #v[[2], [3, 4, 7], [0, 3, 6, 10], [1, 2], [1, 5], [4, 6], [2, 5], [1, 8], [7, 9], [8, 10], [2, 9]]

private def witness257 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled257 : Vector Nat 11 := #v[0, 26, 41, 15, 9, 7, 12, 12, 8, 10, 16]

private def vertices257 : Vector code257.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code257.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code257.extra 3))⟩]

private def edges257 : List (code257.Vertex × code257.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code257.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code257.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code257.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code257.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code257.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code257.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code257.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code257.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code257.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code257.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code257.extra 3))⟩, Sum.inl 2)]

private def code258 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 2, 2, 4].get⟩

private def adj258 : Vector (List (Fin 11)) 11 := #v[[2], [3, 5, 7], [0, 4, 6, 10], [1, 4], [2, 3], [1, 6], [2, 5], [1, 8], [7, 9], [8, 10], [2, 9]]

private def witness258 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 3), (1, 1), (4, 3), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 3), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled258 : Vector Nat 11 := #v[0, 68, 118, 30, 36, 30, 36, 38, 30, 36, 52]

private def vertices258 : Vector code258.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code258.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code258.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code258.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code258.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code258.extra 3))⟩]

private def edges258 : List (code258.Vertex × code258.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code258.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code258.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code258.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code258.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code258.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code258.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code258.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code258.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code258.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code258.extra 3))⟩, Sum.inl 2)]

private def code259 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[0, 2, 3, 3].get⟩

private def adj259 : Vector (List (Fin 11)) 11 := #v[[2], [3, 5, 8], [0, 4, 7, 10], [1, 4], [2, 3], [1, 6], [5, 7], [2, 6], [1, 9], [8, 10], [2, 9]]

private def witness259 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled259 : Vector Nat 11 := #v[0, 21, 39, 10, 12, 10, 10, 14, 10, 10, 14]

private def vertices259 : Vector code259.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code259.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code259.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code259.extra 3))⟩]

private def edges259 : List (code259.Vertex × code259.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code259.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code259.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code259.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code259.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code259.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code259.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code259.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code259.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code259.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code259.extra 3))⟩, Sum.inl 2)]

private def code260 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 1, 6].get⟩

private def adj260 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 5], [1, 2, 4, 10], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness260 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (3, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled260 : Vector Nat 11 := #v[0, 18, 25, 47, 0, 19, 13, 9, 11, 17, 23]

private def vertices260 : Vector code260.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code260.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code260.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code260.extra 3))⟩]

private def edges260 : List (code260.Vertex × code260.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code260.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code260.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code260.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code260.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code260.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code260.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code260.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code260.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code260.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code260.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code260.extra 3))⟩, Sum.inl 2)]

private def code261 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 2, 5].get⟩

private def adj261 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 5, 10], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness261 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled261 : Vector Nat 11 := #v[0, 18, 29, 51, 3, 5, 16, 8, 6, 12, 20]

private def vertices261 : Vector code261.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code261.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code261.extra 3))⟩]

private def edges261 : List (code261.Vertex × code261.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code261.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code261.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code261.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code261.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code261.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code261.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code261.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code261.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code261.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code261.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code261.extra 3))⟩, Sum.inl 2)]

private def code262 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 0, 3, 4].get⟩

private def adj262 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 7], [1, 2, 6, 10], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [3, 9]]

private def witness262 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled262 : Vector Nat 11 := #v[0, 18, 31, 53, 6, 2, 10, 12, 5, 7, 16]

private def vertices262 : Vector code262.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code262.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code262.extra 3))⟩]

private def edges262 : List (code262.Vertex × code262.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code262.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code262.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code262.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code262.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code262.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code262.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code262.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code262.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code262.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code262.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code262.extra 3))⟩, Sum.inl 2)]

private def code263 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 1, 5].get⟩

private def adj263 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 4, 5, 10], [2, 3], [2, 3], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness263 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(6, 3), (5, 3), (2, 1), (4, 3), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled263 : Vector Nat 11 := #v[0, 54, 67, 143, 31, 31, 44, 28, 28, 44, 64]

private def vertices263 : Vector code263.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code263.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code263.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code263.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code263.extra 3))⟩]

private def edges263 : List (code263.Vertex × code263.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code263.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code263.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code263.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code263.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code263.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code263.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code263.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code263.extra 3))⟩, Sum.inl 2)]

private def code264 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 2, 4].get⟩

private def adj264 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 7], [1, 4, 6, 10], [2, 3], [2, 6], [3, 5], [2, 8], [7, 9], [8, 10], [3, 9]]

private def witness264 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled264 : Vector Nat 11 := #v[0, 18, 20, 48, 14, 5, 9, 10, 7, 11, 18]

private def vertices264 : Vector code264.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code264.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code264.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code264.extra 3))⟩]

private def edges264 : List (code264.Vertex × code264.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code264.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code264.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code264.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code264.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code264.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code264.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code264.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code264.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code264.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code264.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code264.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code264.extra 3))⟩, Sum.inl 2)]

private def code265 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 1, 3, 3].get⟩

private def adj265 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 8], [1, 4, 7, 10], [2, 3], [2, 6], [5, 7], [3, 6], [2, 9], [8, 10], [3, 9]]

private def witness265 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled265 : Vector Nat 11 := #v[0, 54, 65, 149, 46, 23, 22, 41, 23, 22, 41]

private def vertices265 : Vector code265.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code265.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code265.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code265.extra 3))⟩]

private def edges265 : List (code265.Vertex × code265.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code265.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code265.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code265.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code265.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code265.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code265.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code265.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code265.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code265.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code265.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code265.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code265.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[37, 288, 289, 289],
  [32, 288, 289, 295],
  [32, 288, 290, 294],
  [32, 288, 291, 293],
  [32, 288, 292, 292],
  [32, 289, 289, 294],
  [32, 289, 290, 293],
  [32, 289, 291, 292],
  [32, 290, 290, 292],
  [32, 290, 291, 291],
  [33, 288, 289, 294],
  [33, 288, 290, 293],
  [33, 288, 291, 292],
  [33, 289, 289, 293],
  [33, 289, 290, 292],
  [33, 289, 291, 291]]

macro "mostafaReplayOrbit3At250N16" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code250 adj250 witness250 scaled250 2 vertices250 edges250 [37, 288, 289, 289]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code251 adj251 witness251 scaled251 2 vertices251 edges251 [32, 288, 289, 295]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code252 adj252 witness252 scaled252 6 vertices252 edges252 [32, 288, 290, 294]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code253 adj253 witness253 scaled253 2 vertices253 edges253 [32, 288, 291, 293]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code254 adj254 witness254 scaled254 6 vertices254 edges254 [32, 288, 292, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code255 adj255 witness255 scaled255 2 vertices255 edges255 [32, 289, 289, 294]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code256 adj256 witness256 scaled256 2 vertices256 edges256 [32, 289, 290, 293]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code257 adj257 witness257 scaled257 2 vertices257 edges257 [32, 289, 291, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code258 adj258 witness258 scaled258 6 vertices258 edges258 [32, 290, 290, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code259 adj259 witness259 scaled259 2 vertices259 edges259 [32, 290, 291, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code260 adj260 witness260 scaled260 2 vertices260 edges260 [33, 288, 289, 294]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code261 adj261 witness261 scaled261 2 vertices261 edges261 [33, 288, 290, 293]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code262 adj262 witness262 scaled262 2 vertices262 edges262 [33, 288, 291, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code263 adj263 witness263 scaled263 6 vertices263 edges263 [33, 289, 289, 293]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code264 adj264 witness264 scaled264 2 vertices264 edges264 [33, 289, 290, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code265 adj265 witness265 scaled265 6 vertices265 edges265 [33, 289, 291, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At250N16
