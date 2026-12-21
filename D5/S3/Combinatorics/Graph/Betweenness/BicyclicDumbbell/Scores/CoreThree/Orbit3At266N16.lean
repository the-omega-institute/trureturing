/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At266N16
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
namespace Orbit3At266N16

private def code266 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[1, 2, 2, 3].get⟩

private def adj266 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 8], [1, 5, 7, 10], [2, 5], [3, 4], [2, 7], [3, 6], [2, 9], [8, 10], [3, 9]]

private def witness266 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled266 : Vector Nat 11 := #v[0, 18, 16, 48, 8, 12, 8, 12, 8, 10, 16]

private def vertices266 : Vector code266.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code266.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code266.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code266.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code266.extra 3))⟩]

private def edges266 : List (code266.Vertex × code266.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code266.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code266.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code266.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code266.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code266.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code266.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code266.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code266.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code266.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code266.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code266.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code266.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code266.extra 3))⟩, Sum.inl 2)]

private def code267 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 1, 5].get⟩

private def adj267 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 4], [2, 3, 5, 10], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness267 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled267 : Vector Nat 11 := #v[0, 18, 23, 32, 53, 0, 15, 7, 6, 13, 21]

private def vertices267 : Vector code267.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code267.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code267.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code267.extra 3))⟩]

private def edges267 : List (code267.Vertex × code267.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code267.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code267.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code267.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code267.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code267.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code267.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code267.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code267.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code267.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code267.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code267.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code267.extra 3))⟩, Sum.inl 2)]

private def code268 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 2, 4].get⟩

private def adj268 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 6, 10], [2, 6], [4, 5], [2, 8], [7, 9], [8, 10], [4, 9]]

private def witness268 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(4, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 2), (3, 2), (3, 1), (4, 3), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled268 : Vector Nat 11 := #v[0, 54, 80, 96, 170, 8, 17, 33, 14, 23, 51]

private def vertices268 : Vector code268.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code268.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code268.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code268.extra 3))⟩]

private def edges268 : List (code268.Vertex × code268.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code268.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code268.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code268.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code268.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code268.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code268.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code268.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code268.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code268.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code268.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code268.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code268.extra 3))⟩, Sum.inl 2)]

private def code269 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 0, 3, 3].get⟩

private def adj269 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 8], [1, 4], [2, 3, 7, 10], [2, 6], [5, 7], [4, 6], [2, 9], [8, 10], [4, 9]]

private def witness269 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled269 : Vector Nat 11 := #v[0, 18, 27, 32, 57, 5, 2, 11, 5, 2, 11]

private def vertices269 : Vector code269.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code269.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code269.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code269.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code269.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code269.extra 3))⟩]

private def edges269 : List (code269.Vertex × code269.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code269.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code269.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code269.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code269.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code269.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code269.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code269.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code269.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code269.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code269.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code269.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code269.extra 3))⟩, Sum.inl 2)]

private def code270 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 1, 4].get⟩

private def adj270 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 6, 7], [1, 4], [3, 5, 6, 10], [2, 4], [2, 4], [2, 8], [7, 9], [8, 10], [4, 9]]

private def witness270 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled270 : Vector Nat 11 := #v[0, 18, 17, 32, 53, 9, 9, 8, 6, 12, 20]

private def vertices270 : Vector code270.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code270.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code270.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code270.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code270.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code270.extra 3))⟩]

private def edges270 : List (code270.Vertex × code270.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code270.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code270.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code270.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code270.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code270.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code270.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code270.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code270.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code270.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code270.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code270.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code270.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code270.extra 3))⟩, Sum.inl 2)]

private def code271 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 1, 2, 3].get⟩

private def adj271 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 6, 8], [1, 4], [3, 5, 7, 10], [2, 4], [2, 7], [4, 6], [2, 9], [8, 10], [4, 9]]

private def witness271 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled271 : Vector Nat 11 := #v[0, 18, 15, 32, 54, 13, 4, 10, 6, 7, 15]

private def vertices271 : Vector code271.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code271.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code271.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code271.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code271.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code271.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code271.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code271.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code271.extra 3))⟩]

private def edges271 : List (code271.Vertex × code271.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code271.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code271.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code271.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code271.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code271.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code271.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code271.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code271.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code271.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code271.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code271.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code271.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code271.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code271.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code271.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code271.extra 3))⟩, Sum.inl 2)]

private def code272 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[2, 2, 2, 2].get⟩

private def adj272 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 9], [1, 4], [3, 6, 8, 10], [2, 6], [4, 5], [2, 8], [4, 7], [2, 10], [4, 9]]

private def witness272 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 3), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (5, 3), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 3), (5, 3), (0, 1), (4, 3), (3, 3), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 3), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 3), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled272 : Vector Nat 11 := #v[0, 54, 36, 96, 162, 20, 38, 20, 38, 20, 38]

private def vertices272 : Vector code272.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code272.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code272.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code272.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code272.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code272.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code272.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code272.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code272.extra 3))⟩]

private def edges272 : List (code272.Vertex × code272.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code272.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code272.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code272.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code272.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code272.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code272.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code272.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code272.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code272.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code272.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code272.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code272.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code272.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code272.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code272.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code272.extra 3))⟩, Sum.inl 2)]

private def code273 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 0, 1, 4].get⟩

private def adj273 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 5], [2, 5, 6, 10], [3, 4], [2, 4], [2, 8], [7, 9], [8, 10], [4, 9]]

private def witness273 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (2, 1), (5, 2), (3, 2), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled273 : Vector Nat 11 := #v[0, 18, 20, 32, 56, 42, 0, 10, 4, 8, 18]

private def vertices273 : Vector code273.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code273.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code273.extra 3))⟩]

private def edges273 : List (code273.Vertex × code273.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code273.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code273.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code273.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code273.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code273.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code273.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code273.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code273.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code273.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code273.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code273.extra 3))⟩, Sum.inl 2)]

private def code274 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 0, 2, 3].get⟩

private def adj274 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 5, 7, 10], [3, 4], [2, 7], [4, 6], [2, 9], [8, 10], [4, 9]]

private def witness274 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled274 : Vector Nat 11 := #v[0, 18, 22, 32, 58, 42, 2, 6, 4, 2, 12]

private def vertices274 : Vector code274.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code274.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code274.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code274.extra 3))⟩]

private def edges274 : List (code274.Vertex × code274.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code274.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code274.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code274.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code274.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code274.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code274.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code274.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code274.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code274.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code274.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code274.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code274.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code274.extra 3))⟩, Sum.inl 2)]

private def code275 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 1, 1, 3].get⟩

private def adj275 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 8], [1, 6], [5, 6, 7, 10], [2, 4], [3, 4], [2, 4], [2, 9], [8, 10], [4, 9]]

private def witness275 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (4, 1), (5, 1), (3, 1), (5, 1), (7, 3), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (6, 3), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (2, 2), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 3), (6, 3), (1, 1), (5, 3), (3, 3), (2, 1), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 3), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled275 : Vector Nat 11 := #v[0, 54, 41, 96, 169, 27, 126, 27, 14, 18, 46]

private def vertices275 : Vector code275.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code275.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code275.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code275.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code275.extra 3))⟩]

private def edges275 : List (code275.Vertex × code275.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code275.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code275.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code275.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code275.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code275.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code275.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code275.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code275.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code275.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code275.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code275.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code275.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code275.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code275.extra 3))⟩, Sum.inl 2)]

private def code276 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[3, 1, 2, 2].get⟩

private def adj276 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 6, 8, 10], [2, 4], [3, 4], [2, 8], [4, 7], [2, 10], [4, 9]]

private def witness276 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled276 : Vector Nat 11 := #v[0, 18, 8, 32, 56, 10, 42, 3, 11, 3, 11]

private def vertices276 : Vector code276.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code276.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code276.extra 3))⟩]

private def edges276 : List (code276.Vertex × code276.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code276.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code276.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code276.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code276.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code276.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code276.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code276.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code276.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code276.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code276.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code276.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code276.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code276.extra 3))⟩, Sum.inl 2)]

private def code277 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 0, 1, 3].get⟩

private def adj277 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 6, 7, 10], [3, 7], [2, 4], [4, 5], [2, 9], [8, 10], [4, 9]]

private def witness277 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled277 : Vector Nat 11 := #v[0, 18, 15, 32, 55, 42, 0, 48, 3, 2, 13]

private def vertices277 : Vector code277.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code277.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code277.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code277.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code277.extra 3))⟩]

private def edges277 : List (code277.Vertex × code277.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code277.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code277.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code277.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code277.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code277.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code277.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code277.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code277.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code277.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code277.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code277.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code277.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code277.extra 3))⟩, Sum.inl 2)]

private def code278 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 0, 2, 2].get⟩

private def adj278 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 9], [1, 5], [2, 7, 8, 10], [3, 8], [2, 7], [4, 6], [4, 5], [2, 10], [4, 9]]

private def witness278 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (2, 1), (3, 3)], #v[(6, 1), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 3), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (1, 1), (5, 2), (2, 2), (4, 2), (2, 1), (3, 3), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (3, 3), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled278 : Vector Nat 11 := #v[0, 54, 50, 96, 170, 126, 5, 20, 144, 5, 20]

private def vertices278 : Vector code278.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code278.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code278.extra 3))⟩]

private def edges278 : List (code278.Vertex × code278.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code278.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code278.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code278.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code278.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code278.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code278.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code278.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code278.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code278.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code278.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code278.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code278.extra 3))⟩, Sum.inl 2)]

private def code279 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[4, 1, 1, 2].get⟩

private def adj279 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 8, 10], [2, 4], [3, 8], [2, 4], [4, 6], [2, 10], [4, 9]]

private def witness279 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (7, 2), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 2), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (6, 1), (5, 1)], #v[(7, 2), (6, 2), (0, 1), (5, 2), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (5, 2), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 2), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled279 : Vector Nat 11 := #v[0, 18, 5, 32, 55, 6, 42, 6, 48, 2, 12]

private def vertices279 : Vector code279.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code279.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code279.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code279.extra 3))⟩]

private def edges279 : List (code279.Vertex × code279.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code279.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code279.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code279.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code279.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code279.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code279.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code279.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code279.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code279.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code279.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code279.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code279.extra 3))⟩, Sum.inl 2)]

private def code280 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[5, 0, 1, 2].get⟩

private def adj280 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 8], [1, 5], [2, 6, 9, 10], [3, 7], [2, 4], [5, 10], [2, 9], [4, 8], [4, 7]]

private def witness280 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (8, 2), (7, 1), (5, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (7, 2), (6, 1), (4, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (6, 2), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(8, 2), (7, 2), (1, 1), (6, 2), (2, 2), (5, 2), (2, 1), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(7, 1), (6, 1), (2, 2), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled280 : Vector Nat 11 := #v[0, 18, 9, 32, 51, 42, 0, 48, 1, 7, 50]

private def vertices280 : Vector code280.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code280.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code280.extra 0))⟩]

private def edges280 : List (code280.Vertex × code280.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code280.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code280.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code280.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code280.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code280.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code280.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code280.extra 3))⟩, Sum.inl 2)]

private def code281 : Code 3 4 := ⟨#v[0, 1, 1, 1].get, #v[2, 2, 2, 2].get, #v[5, 1, 1, 1].get⟩

private def adj281 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 9], [1, 6], [5, 7, 9, 10], [2, 4], [3, 8], [2, 4], [6, 10], [2, 4], [4, 8]]

private def witness281 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (8, 3), (2, 1), (6, 1), (7, 1), (3, 1), (7, 1), (4, 1), (7, 1), (5, 1)], #v[(1, 1), (0, 1), (7, 3), (1, 1), (5, 1), (6, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1)], #v[(8, 3), (7, 3), (0, 1), (6, 3), (2, 3), (1, 1), (5, 3), (1, 1), (4, 3), (1, 1), (3, 3)], #v[(2, 1), (1, 1), (6, 3), (0, 1), (4, 1), (5, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 3), (4, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 2), (2, 1)], #v[(3, 1), (2, 1), (5, 3), (1, 1), (3, 1), (4, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 2), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 3), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled281 : Vector Nat 11 := #v[0, 54, 9, 96, 153, 14, 126, 14, 144, 14, 150]

private def vertices281 : Vector code281.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code281.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code281.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code281.extra 0))⟩]

private def edges281 : List (code281.Vertex × code281.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code281.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code281.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code281.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code281.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code281.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code281.extra 2))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code281.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code281.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[33, 290, 290, 291],
  [34, 288, 289, 293],
  [34, 288, 290, 292],
  [34, 288, 291, 291],
  [34, 289, 289, 292],
  [34, 289, 290, 291],
  [34, 290, 290, 290],
  [35, 288, 289, 292],
  [35, 288, 290, 291],
  [35, 289, 289, 291],
  [35, 289, 290, 290],
  [36, 288, 289, 291],
  [36, 288, 290, 290],
  [36, 289, 289, 290],
  [37, 288, 289, 290],
  [37, 289, 289, 289]]

macro "mostafaReplayOrbit3At266N16" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code266 adj266 witness266 scaled266 2 vertices266 edges266 [33, 290, 290, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code267 adj267 witness267 scaled267 2 vertices267 edges267 [34, 288, 289, 293]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code268 adj268 witness268 scaled268 6 vertices268 edges268 [34, 288, 290, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code269 adj269 witness269 scaled269 2 vertices269 edges269 [34, 288, 291, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code270 adj270 witness270 scaled270 2 vertices270 edges270 [34, 289, 289, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code271 adj271 witness271 scaled271 2 vertices271 edges271 [34, 289, 290, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code272 adj272 witness272 scaled272 6 vertices272 edges272 [34, 290, 290, 290]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code273 adj273 witness273 scaled273 2 vertices273 edges273 [35, 288, 289, 292]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code274 adj274 witness274 scaled274 2 vertices274 edges274 [35, 288, 290, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code275 adj275 witness275 scaled275 6 vertices275 edges275 [35, 289, 289, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code276 adj276 witness276 scaled276 2 vertices276 edges276 [35, 289, 290, 290]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code277 adj277 witness277 scaled277 2 vertices277 edges277 [36, 288, 289, 291]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code278 adj278 witness278 scaled278 6 vertices278 edges278 [36, 288, 290, 290]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code279 adj279 witness279 scaled279 2 vertices279 edges279 [36, 289, 289, 290]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code280 adj280 witness280 scaled280 2 vertices280 edges280 [37, 288, 289, 290]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code281 adj281 witness281 scaled281 6 vertices281 edges281 [37, 289, 289, 289]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At266N16
