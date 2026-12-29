/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At26N16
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
namespace Orbit3At26N16

private def code26 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 1, 1, 2].get⟩

private def adj26 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5, 6, 7], [1, 6], [5, 7, 8, 9], [2, 4], [2, 3], [2, 4], [4, 9], [4, 8]]

private def witness26 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (5, 1), (7, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (4, 1), (6, 2), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (3, 1), (5, 2), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (1, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (4, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled26 : Vector Nat 10 := #v[0, 16, 41, 28, 29, 15, 36, 15, 0, 0]

private def vertices26 : Vector code26.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code26.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code26.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code26.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩]

private def edges26 : List (code26.Vertex × code26.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code26.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code26.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code26.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code26.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code26.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code26.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code26.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code26.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inl 2)]

private def code27 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 1, 7].get⟩

private def adj27 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 3, 4, 10], [1, 2], [2, 5], [4, 6], [5, 7], [6, 8], [7, 9], [8, 10], [2, 9]]

private def witness27 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled27 : Vector Nat 11 := #v[0, 18, 51, 0, 24, 18, 12, 9, 12, 18, 24]

private def vertices27 : Vector code27.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code27.extra 3))⟩]

private def edges27 : List (code27.Vertex × code27.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code27.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inl 2)]

private def code28 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 2, 6].get⟩

private def adj28 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 4, 5, 10], [1, 4], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [2, 9]]

private def witness28 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (5, 2), (4, 2), (3, 2)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled28 : Vector Nat 11 := #v[0, 25, 56, 2, 7, 22, 14, 6, 6, 14, 22]

private def vertices28 : Vector code28.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code28.extra 3))⟩]

private def edges28 : List (code28.Vertex × code28.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code28.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inl 2)]

private def code29 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 3, 5].get⟩

private def adj29 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 5, 6, 10], [1, 4], [3, 5], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [2, 9]]

private def witness29 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (5, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled29 : Vector Nat 11 := #v[0, 30, 58, 4, 2, 12, 19, 9, 4, 9, 19]

private def vertices29 : Vector code29.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code29.extra 3))⟩]

private def edges29 : List (code29.Vertex × code29.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code29.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code29.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code29.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code29.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code29.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inl 2)]

private def code30 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 4, 4].get⟩

private def adj30 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 6, 7, 10], [1, 4], [3, 5], [4, 6], [2, 5], [2, 8], [7, 9], [8, 10], [2, 9]]

private def witness30 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled30 : Vector Nat 11 := #v[0, 34, 57, 11, 5, 8, 17, 14, 2, 2, 14]

private def vertices30 : Vector code30.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code30.extra 3))⟩]

private def edges30 : List (code30.Vertex × code30.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code30.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code30.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code30.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code30.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code30.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code30.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inl 2)]

private def code31 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 5, 3].get⟩

private def adj31 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 7, 9, 10], [1, 4], [3, 5], [4, 6], [5, 10], [2, 8], [7, 9], [2, 8], [2, 6]]

private def witness31 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled31 : Vector Nat 11 := #v[0, 36, 53, 16, 8, 6, 12, 8, 1, 8, 20]

private def vertices31 : Vector code31.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code31.extra 2))⟩]

private def edges31 : List (code31.Vertex × code31.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code31.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code31.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code31.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code31.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code31.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inl 2)]

private def code32 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 1, 6].get⟩

private def adj32 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 4], [3, 4, 5, 10], [1, 2], [1, 2], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [2, 9]]

private def witness32 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (5, 2), (5, 2), (4, 2), (3, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled32 : Vector Nat 11 := #v[0, 19, 55, 14, 14, 22, 14, 6, 6, 14, 22]

private def vertices32 : Vector code32.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code32.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code32.extra 3))⟩]

private def edges32 : List (code32.Vertex × code32.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code32.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code32.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inl 2)]

private def code33 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 2, 5].get⟩

private def adj33 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 4], [3, 5, 6, 10], [1, 2], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [2, 9]]

private def witness33 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled33 : Vector Nat 11 := #v[0, 20, 56, 24, 4, 12, 19, 9, 4, 9, 19]

private def vertices33 : Vector code33.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code33.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code33.extra 3))⟩]

private def edges33 : List (code33.Vertex × code33.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code33.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code33.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code33.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inl 2)]

private def code34 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 3, 4].get⟩

private def adj34 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 4], [3, 6, 7, 10], [1, 2], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [8, 10], [2, 9]]

private def witness34 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled34 : Vector Nat 11 := #v[0, 26, 55, 27, 7, 9, 16, 14, 2, 2, 14]

private def vertices34 : Vector code34.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code34.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code34.extra 3))⟩]

private def edges34 : List (code34.Vertex × code34.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code34.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code34.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code34.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code34.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code34.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code34.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code34.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code34.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inl 2)]

private def code35 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 4, 3].get⟩

private def adj35 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 4], [3, 7, 8, 10], [1, 2], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [8, 10], [2, 9]]

private def witness35 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (5, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled35 : Vector Nat 11 := #v[0, 30, 51, 28, 10, 8, 12, 18, 8, 1, 8]

private def vertices35 : Vector code35.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code35.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code35.extra 3))⟩]

private def edges35 : List (code35.Vertex × code35.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code35.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code35.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code35.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code35.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code35.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code35.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code35.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code35.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code35.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inl 2)]

private def code36 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 2, 4].get⟩

private def adj36 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [4, 6, 7, 10], [1, 4], [2, 3], [1, 6], [2, 5], [2, 8], [7, 9], [8, 10], [2, 9]]

private def witness36 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled36 : Vector Nat 11 := #v[0, 22, 54, 15, 21, 15, 21, 14, 2, 2, 14]

private def vertices36 : Vector code36.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code36.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code36.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code36.extra 3))⟩]

private def edges36 : List (code36.Vertex × code36.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code36.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code36.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code36.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code36.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code36.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code36.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code36.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code36.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code36.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code36.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code36.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code36.extra 3))⟩, Sum.inl 2)]

private def code37 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 3, 3].get⟩

private def adj37 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [4, 7, 8, 10], [1, 4], [2, 3], [1, 6], [5, 7], [2, 6], [2, 9], [8, 10], [2, 9]]

private def witness37 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled37 : Vector Nat 11 := #v[0, 24, 49, 22, 26, 10, 14, 18, 8, 1, 8]

private def vertices37 : Vector code37.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code37.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code37.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code37.extra 3))⟩]

private def edges37 : List (code37.Vertex × code37.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code37.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code37.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code37.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code37.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code37.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code37.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code37.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code37.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code37.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code37.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code37.extra 3))⟩, Sum.inl 2)]

private def code38 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 1, 6].get⟩

private def adj38 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5, 10], [2, 3], [3, 6], [5, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness38 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled38 : Vector Nat 11 := #v[0, 9, 16, 27, 0, 11, 7, 3, 3, 7, 11]

private def vertices38 : Vector code38.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code38.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code38.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code38.extra 3))⟩]

private def edges38 : List (code38.Vertex × code38.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code38.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code38.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code38.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code38.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code38.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code38.extra 3))⟩, Sum.inl 2)]

private def code39 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 2, 5].get⟩

private def adj39 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6, 10], [2, 5], [3, 4], [3, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness39 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 4), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (5, 4), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled39 : Vector Nat 11 := #v[0, 36, 76, 114, 6, 12, 38, 18, 8, 18, 38]

private def vertices39 : Vector code39.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code39.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code39.extra 3))⟩]

private def edges39 : List (code39.Vertex × code39.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code39.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code39.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code39.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code39.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code39.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code39.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code39.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code39.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code39.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inl 2)]

private def code40 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 3, 4].get⟩

private def adj40 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 6, 7, 10], [2, 5], [4, 6], [3, 5], [3, 8], [7, 9], [8, 10], [3, 9]]

private def witness40 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled40 : Vector Nat 11 := #v[0, 9, 21, 28, 3, 1, 5, 7, 1, 1, 7]

private def vertices40 : Vector code40.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code40.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code40.extra 3))⟩]

private def edges40 : List (code40.Vertex × code40.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code40.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code40.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code40.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code40.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code40.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code40.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code40.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code40.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code40.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inl 2)]

private def code41 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 4, 3].get⟩

private def adj41 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 7, 8, 10], [2, 5], [4, 6], [5, 7], [3, 6], [3, 9], [8, 10], [3, 9]]

private def witness41 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (5, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled41 : Vector Nat 11 := #v[0, 36, 90, 106, 26, 12, 14, 30, 16, 2, 16]

private def vertices41 : Vector code41.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code41.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code41.extra 3))⟩]

private def edges41 : List (code41.Vertex × code41.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code41.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code41.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code41.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code41.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code41.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code41.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code41.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code41.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[19, 289, 289, 546],
  [16, 288, 289, 551],
  [16, 288, 290, 550],
  [16, 288, 291, 549],
  [16, 288, 292, 548],
  [16, 288, 293, 547],
  [16, 289, 289, 550],
  [16, 289, 290, 549],
  [16, 289, 291, 548],
  [16, 289, 292, 547],
  [16, 290, 290, 548],
  [16, 290, 291, 547],
  [17, 288, 289, 550],
  [17, 288, 290, 549],
  [17, 288, 291, 548],
  [17, 288, 292, 547]]

macro "mostafaReplayOrbit3At26N16" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code26 adj26 witness26 scaled26 2 vertices26 edges26 [19, 289, 289, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code27 adj27 witness27 scaled27 2 vertices27 edges27 [16, 288, 289, 551]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code28 adj28 witness28 scaled28 2 vertices28 edges28 [16, 288, 290, 550]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code29 adj29 witness29 scaled29 2 vertices29 edges29 [16, 288, 291, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code30 adj30 witness30 scaled30 2 vertices30 edges30 [16, 288, 292, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code31 adj31 witness31 scaled31 2 vertices31 edges31 [16, 288, 293, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code32 adj32 witness32 scaled32 2 vertices32 edges32 [16, 289, 289, 550]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code33 adj33 witness33 scaled33 2 vertices33 edges33 [16, 289, 290, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code34 adj34 witness34 scaled34 2 vertices34 edges34 [16, 289, 291, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code35 adj35 witness35 scaled35 2 vertices35 edges35 [16, 289, 292, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code36 adj36 witness36 scaled36 2 vertices36 edges36 [16, 290, 290, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code37 adj37 witness37 scaled37 2 vertices37 edges37 [16, 290, 291, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code38 adj38 witness38 scaled38 1 vertices38 edges38 [17, 288, 289, 550]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code39 adj39 witness39 scaled39 4 vertices39 edges39 [17, 288, 290, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code40 adj40 witness40 scaled40 1 vertices40 edges40 [17, 288, 291, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code41 adj41 witness41 scaled41 4 vertices41 edges41 [17, 288, 292, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At26N16
