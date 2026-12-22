/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At26N16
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
namespace Orbit5At26N16

private def code26 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 3, 4, 4, 4, 4].get, #v[0, 0, 0, 2, 0, 3].get⟩

private def adj26 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 7], [2, 3, 6, 9], [2, 6], [4, 5], [3, 8], [7, 9], [4, 8]]

private def witness26 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (4, 2), (4, 2), (3, 2)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled26 : Vector Nat 10 := #v[0, 0, 22, 26, 46, 2, 6, 4, 2, 10]

private def vertices26 : Vector code26.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code26.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code26.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code26.extra 5))⟩]

private def edges26 : List (code26.Vertex × code26.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code26.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code26.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code26.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code26.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code26.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code26.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code26.extra 5))⟩, Sum.inl 4)]

private def code27 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 3, 4, 4, 4, 4].get, #v[0, 0, 0, 2, 1, 2].get⟩

private def adj27 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 7, 8], [2, 6, 7, 9], [2, 6], [4, 5], [3, 4], [3, 9], [4, 8]]

private def witness27 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (3, 2)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled27 : Vector Nat 10 := #v[0, 0, 22, 18, 44, 2, 6, 20, 4, 10]

private def vertices27 : Vector code27.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code27.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code27.extra 5))⟩]

private def edges27 : List (code27.Vertex × code27.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code27.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code27.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code27.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code27.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code27.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code27.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code27.extra 5))⟩, Sum.inl 4)]

private def code28 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 3, 4, 4, 4, 4].get, #v[0, 0, 0, 3, 1, 1].get⟩

private def adj28 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 8, 9], [2, 7, 8, 9], [2, 6], [5, 7], [4, 6], [3, 4], [3, 4]]

private def witness28 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (3, 2), (5, 2), (5, 2), (4, 2), (2, 1), (2, 1)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (4, 2), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (3, 2), (1, 1), (2, 2), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled28 : Vector Nat 10 := #v[0, 0, 26, 17, 45, 4, 2, 10, 12, 12]

private def vertices28 : Vector code28.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code28.extra 5))⟩]

private def edges28 : List (code28.Vertex × code28.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code28.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code28.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code28.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code28.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code28.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code28.extra 5))⟩, Sum.inl 4)]

private def code29 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 3, 4, 4, 4, 4].get, #v[0, 0, 1, 1, 1, 2].get⟩

private def adj29 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 7, 8], [5, 6, 7, 9], [2, 4], [2, 4], [3, 4], [3, 9], [4, 8]]

private def witness29 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (4, 2)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (3, 2)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 2), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled29 : Vector Nat 10 := #v[0, 0, 17, 18, 43, 12, 12, 20, 4, 10]

private def vertices29 : Vector code29.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code29.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code29.extra 5))⟩]

private def edges29 : List (code29.Vertex × code29.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code29.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code29.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code29.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code29.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code29.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code29.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code29.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code29.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code29.extra 5))⟩, Sum.inl 4)]

private def code30 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 3, 4, 4, 4, 4].get, #v[0, 1, 0, 2, 0, 2].get⟩

private def adj30 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 4], [3, 5, 8], [2, 4, 7, 9], [2, 7], [5, 6], [4, 9], [5, 8]]

private def witness30 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (4, 2), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (3, 2), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (4, 4), (3, 2)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (2, 2), (4, 4), (3, 2), (0, 1), (1, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (2, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled30 : Vector Nat 10 := #v[0, 0, 44, 32, 66, 90, 4, 12, 6, 10]

private def vertices30 : Vector code30.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code30.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code30.extra 5))⟩]

private def edges30 : List (code30.Vertex × code30.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code30.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code30.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code30.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code30.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code30.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code30.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code30.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code30.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code30.extra 5))⟩, Sum.inl 4)]

private def code31 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 3, 4, 4, 4, 4].get, #v[0, 1, 0, 2, 1, 1].get⟩

private def adj31 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 4], [3, 8, 9], [2, 7, 8, 9], [2, 7], [5, 6], [4, 5], [4, 5]]

private def witness31 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (2, 1), (4, 2), (6, 4), (5, 2), (3, 1), (3, 1)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (3, 2), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (1, 1), (3, 2), (5, 4), (4, 2), (2, 1), (2, 1)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (2, 2), (4, 4), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (6, 4), (1, 1), (5, 4), (4, 4), (2, 2), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(3, 2), (5, 2), (2, 2), (4, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2), (0, 1)]]

private def scaled31 : Vector Nat 10 := #v[0, 0, 44, 32, 58, 86, 4, 12, 30, 30]

private def vertices31 : Vector code31.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code31.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code31.extra 5))⟩]

private def edges31 : List (code31.Vertex × code31.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code31.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code31.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code31.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code31.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code31.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code31.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code31.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code31.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code31.extra 5))⟩, Sum.inl 4)]

private def code32 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 3, 4, 4, 4, 4].get, #v[0, 1, 1, 1, 0, 2].get⟩

private def adj32 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 4], [3, 5, 8], [4, 6, 7, 9], [2, 5], [2, 5], [4, 9], [5, 8]]

private def witness32 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (5, 4), (4, 2)], #v[(6, 2), (0, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(1, 1), (5, 2), (0, 1), (4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (4, 4), (3, 2)], #v[(5, 2), (1, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (3, 2), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (3, 2), (2, 1)], #v[(5, 4), (3, 1), (4, 4), (2, 1), (1, 1), (2, 2), (3, 2), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (4, 2), (3, 2), (3, 2), (2, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled32 : Vector Nat 10 := #v[0, 0, 34, 32, 66, 88, 24, 24, 6, 10]

private def vertices32 : Vector code32.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code32.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code32.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code32.extra 5))⟩]

private def edges32 : List (code32.Vertex × code32.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code32.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code32.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code32.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code32.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code32.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code32.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code32.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code32.extra 5))⟩, Sum.inl 4)]

private def code33 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 3, 4, 4, 4, 4].get, #v[0, 1, 1, 1, 1, 1].get⟩

private def adj33 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 4], [3, 8, 9], [6, 7, 8, 9], [2, 5], [2, 5], [4, 5], [4, 5]]

private def witness33 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (7, 4), (1, 1), (6, 4), (5, 4), (3, 2), (2, 1), (2, 1), (4, 2), (4, 2)], #v[(7, 4), (0, 1), (6, 4), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (3, 1), (3, 1)], #v[(1, 1), (6, 4), (0, 1), (5, 4), (4, 4), (2, 2), (1, 1), (1, 1), (3, 2), (3, 2)], #v[(6, 4), (1, 1), (5, 4), (0, 1), (1, 1), (3, 2), (4, 2), (4, 2), (2, 1), (2, 1)], #v[(5, 4), (2, 1), (4, 4), (1, 1), (0, 1), (2, 2), (3, 2), (3, 2), (1, 1), (1, 1)], #v[(3, 2), (4, 2), (2, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (3, 2), (1, 1), (0, 1), (2, 2), (2, 1), (2, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (3, 2), (1, 1), (2, 2), (0, 1), (2, 1), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled33 : Vector Nat 10 := #v[0, 0, 34, 32, 58, 84, 24, 24, 30, 30]

private def vertices33 : Vector code33.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code33.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code33.extra 5))⟩]

private def edges33 : List (code33.Vertex × code33.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code33.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code33.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code33.extra 2))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code33.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code33.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code33.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code33.extra 5))⟩, Sum.inl 4)]

private def code34 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 4, 3, 3, 4, 4].get, #v[0, 0, 0, 2, 0, 3].get⟩

private def adj34 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 3, 5], [2, 4, 6], [1, 3, 7, 9], [2, 6], [3, 5], [4, 8], [7, 9], [4, 8]]

private def witness34 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(3, 2), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (3, 2), (4, 2), (3, 2), (2, 2), (5, 4), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled34 : Vector Nat 10 := #v[0, 0, 44, 84, 94, 4, 12, 14, 2, 14]

private def vertices34 : Vector code34.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code34.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code34.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code34.extra 5))⟩]

private def edges34 : List (code34.Vertex × code34.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code34.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code34.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code34.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code34.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code34.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code34.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code34.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code34.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code34.extra 5))⟩, Sum.inl 4)]

private def code35 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 4, 3, 3, 4, 4].get, #v[0, 0, 1, 1, 0, 3].get⟩

private def adj35 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 5, 6], [4, 5, 6], [1, 3, 7, 9], [2, 3], [2, 3], [4, 8], [7, 9], [4, 8]]

private def witness35 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 2), (1, 1), (3, 2), (4, 2), (2, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (0, 1), (4, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(1, 1), (4, 2), (0, 1), (2, 2), (3, 2), (1, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(3, 2), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (2, 1), (4, 2), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 4), (3, 2), (5, 4), (3, 2), (2, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (2, 1), (4, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled35 : Vector Nat 10 := #v[0, 0, 34, 82, 94, 24, 24, 14, 2, 14]

private def vertices35 : Vector code35.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code35.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code35.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code35.extra 5))⟩]

private def edges35 : List (code35.Vertex × code35.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code35.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code35.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code35.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code35.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code35.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code35.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code35.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code35.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code35.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code35.extra 5))⟩, Sum.inl 4)]

private def code36 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 0, 0, 0, 5].get⟩

private def adj36 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 3, 4], [2, 4, 5], [1, 2, 3, 9], [3, 6], [5, 7], [6, 8], [7, 9], [4, 8]]

private def witness36 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled36 : Vector Nat 10 := #v[0, 0, 16, 20, 32, 14, 8, 6, 10, 16]

private def vertices36 : Vector code36.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inr ⟨5, (⟨4, by decide⟩ : Fin (code36.extra 5))⟩]

private def edges36 : List (code36.Vertex × code36.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code36.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code36.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code36.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code36.extra 5))⟩), (Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inr ⟨5, (⟨4, by decide⟩ : Fin (code36.extra 5))⟩), (Sum.inr ⟨5, (⟨4, by decide⟩ : Fin (code36.extra 5))⟩, Sum.inl 4)]

private def code37 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 0, 0, 1, 4].get⟩

private def adj37 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 3, 4], [2, 5, 6], [1, 2, 5, 9], [3, 4], [3, 7], [6, 8], [7, 9], [4, 8]]

private def witness37 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 2), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled37 : Vector Nat 10 := #v[0, 0, 21, 18, 32, 5, 10, 6, 8, 14]

private def vertices37 : Vector code37.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code37.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code37.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code37.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code37.extra 5))⟩]

private def edges37 : List (code37.Vertex × code37.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code37.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code37.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code37.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code37.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code37.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code37.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code37.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code37.extra 5))⟩), (Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code37.extra 5))⟩, Sum.inl 4)]

private def code38 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 0, 0, 2, 3].get⟩

private def adj38 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 3, 4], [2, 5, 7], [1, 2, 6, 9], [3, 6], [4, 5], [3, 8], [7, 9], [4, 8]]

private def witness38 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled38 : Vector Nat 10 := #v[0, 0, 23, 18, 33, 4, 6, 7, 5, 10]

private def vertices38 : Vector code38.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code38.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code38.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code38.extra 5))⟩]

private def edges38 : List (code38.Vertex × code38.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code38.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code38.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code38.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code38.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code38.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code38.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code38.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code38.extra 5))⟩, Sum.inl 4)]

private def code39 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 0, 1, 0, 4].get⟩

private def adj39 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 3, 5], [2, 4, 6], [1, 3, 5, 9], [2, 4], [3, 7], [6, 8], [7, 9], [4, 8]]

private def witness39 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 2), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 2), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (3, 2), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 2), (1, 1), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (4, 2), (3, 1), (2, 1), (3, 2), (4, 3), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 3), (3, 1), (4, 3), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled39 : Vector Nat 10 := #v[0, 0, 56, 81, 102, 22, 35, 16, 17, 37]

private def vertices39 : Vector code39.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code39.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code39.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code39.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code39.extra 5))⟩]

private def edges39 : List (code39.Vertex × code39.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code39.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code39.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code39.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code39.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code39.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code39.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code39.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code39.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code39.extra 5))⟩), (Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code39.extra 5))⟩, Sum.inl 4)]

private def code40 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 0, 1, 1, 3].get⟩

private def adj40 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 3, 5], [2, 6, 7], [1, 5, 6, 9], [2, 4], [3, 4], [3, 8], [7, 9], [4, 8]]

private def witness40 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (0, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled40 : Vector Nat 10 := #v[0, 0, 20, 19, 30, 12, 7, 8, 5, 9]

private def vertices40 : Vector code40.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code40.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code40.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code40.extra 5))⟩]

private def edges40 : List (code40.Vertex × code40.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code40.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code40.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code40.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code40.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code40.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code40.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code40.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code40.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code40.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code40.extra 5))⟩, Sum.inl 4)]

private def code41 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 0, 1, 2, 2].get⟩

private def adj41 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 3, 5], [2, 6, 8], [1, 5, 7, 9], [2, 4], [3, 7], [4, 6], [3, 9], [4, 8]]

private def witness41 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (4, 3), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (4, 3), (1, 1), (0, 1), (3, 3), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (3, 3), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled41 : Vector Nat 10 := #v[0, 0, 64, 54, 90, 40, 19, 22, 19, 22]

private def vertices41 : Vector code41.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code41.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code41.extra 5))⟩]

private def edges41 : List (code41.Vertex × code41.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code41.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code41.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code41.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code41.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code41.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code41.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code41.extra 5))⟩, Sum.inl 4)]

def keys : List (List ℕ) := [[32, 304, 576, 578, 832, 835],
  [32, 304, 576, 578, 833, 834],
  [32, 304, 576, 579, 833, 833],
  [32, 304, 577, 577, 833, 834],
  [32, 305, 576, 578, 832, 834],
  [32, 305, 576, 578, 833, 833],
  [32, 305, 577, 577, 832, 834],
  [32, 305, 577, 577, 833, 833],
  [32, 320, 560, 562, 832, 1091],
  [32, 320, 561, 561, 832, 1091],
  [32, 320, 560, 576, 832, 837],
  [32, 320, 560, 576, 833, 836],
  [32, 320, 560, 576, 834, 835],
  [32, 320, 560, 577, 832, 836],
  [32, 320, 560, 577, 833, 835],
  [32, 320, 560, 577, 834, 834]]

macro "mostafaReplayOrbit5At26N16" : term =>
  `(show MostafaFinal.ScoresOn 5 keys from
      MostafaFourCore.scoresOn_cons_of_compact code26 adj26 witness26 scaled26 2 vertices26 edges26 [32, 304, 576, 578, 832, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code27 adj27 witness27 scaled27 2 vertices27 edges27 [32, 304, 576, 578, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code28 adj28 witness28 scaled28 2 vertices28 edges28 [32, 304, 576, 579, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code29 adj29 witness29 scaled29 2 vertices29 edges29 [32, 304, 577, 577, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code30 adj30 witness30 scaled30 4 vertices30 edges30 [32, 305, 576, 578, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code31 adj31 witness31 scaled31 4 vertices31 edges31 [32, 305, 576, 578, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code32 adj32 witness32 scaled32 4 vertices32 edges32 [32, 305, 577, 577, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code33 adj33 witness33 scaled33 4 vertices33 edges33 [32, 305, 577, 577, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code34 adj34 witness34 scaled34 4 vertices34 edges34 [32, 320, 560, 562, 832, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code35 adj35 witness35 scaled35 4 vertices35 edges35 [32, 320, 561, 561, 832, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code36 adj36 witness36 scaled36 2 vertices36 edges36 [32, 320, 560, 576, 832, 837]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code37 adj37 witness37 scaled37 2 vertices37 edges37 [32, 320, 560, 576, 833, 836]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code38 adj38 witness38 scaled38 2 vertices38 edges38 [32, 320, 560, 576, 834, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code39 adj39 witness39 scaled39 6 vertices39 edges39 [32, 320, 560, 577, 832, 836]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code40 adj40 witness40 scaled40 2 vertices40 edges40 [32, 320, 560, 577, 833, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code41 adj41 witness41 scaled41 6 vertices41 edges41 [32, 320, 560, 577, 834, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 5))

end Orbit5At26N16
