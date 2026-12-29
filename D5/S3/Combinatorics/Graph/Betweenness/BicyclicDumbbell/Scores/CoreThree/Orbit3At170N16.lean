/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At170N16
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
namespace Orbit3At170N16

private def code170 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 1, 3].get⟩

private def adj170 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 7, 8, 10], [2, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [3, 9]]

private def witness170 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (4, 2), (2, 2), (5, 2), (6, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled170 : Vector Nat 11 := #v[0, 36, 86, 126, 16, 2, 16, 96, 16, 2, 16]

private def vertices170 : Vector code170.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code170.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code170.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code170.extra 3))⟩]

private def edges170 : List (code170.Vertex × code170.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code170.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code170.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code170.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code170.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code170.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code170.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code170.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code170.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code170.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code170.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code170.extra 3))⟩, Sum.inl 2)]

private def code171 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 4, 0, 3].get⟩

private def adj171 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 7], [1, 2, 8, 10], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [3, 9]]

private def witness171 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled171 : Vector Nat 11 := #v[0, 18, 50, 63, 14, 2, 2, 14, 8, 1, 8]

private def vertices171 : Vector code171.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code171.extra 3))⟩]

private def edges171 : List (code171.Vertex × code171.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code171.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code171.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code171.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code171.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code171.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code171.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code171.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code171.extra 3))⟩, Sum.inl 2)]

private def code172 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[2, 3, 0, 3].get⟩

private def adj172 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 7], [1, 4], [2, 3, 8, 10], [2, 6], [5, 7], [2, 6], [4, 9], [8, 10], [4, 9]]

private def witness172 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (5, 4), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled172 : Vector Nat 11 := #v[0, 36, 86, 64, 134, 16, 2, 16, 16, 2, 16]

private def vertices172 : Vector code172.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code172.extra 3))⟩]

private def edges172 : List (code172.Vertex × code172.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code172.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code172.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code172.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code172.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code172.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code172.extra 3))⟩, Sum.inl 2)]

private def code173 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 0, 6].get⟩

private def adj173 : Vector (List (Fin 12)) 12 := #v[[2], [2, 3, 5], [0, 1, 6, 11], [1, 4], [3, 5], [1, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]

private def witness173 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled173 : Vector Nat 12 := #v[0, 49, 74, 9, 1, 9, 26, 16, 6, 6, 16, 26]

private def vertices173 : Vector code173.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code173.extra 3))⟩]

private def edges173 : List (code173.Vertex × code173.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code173.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code173.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code173.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code173.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code173.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code173.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code173.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code173.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code173.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code173.extra 3))⟩, Sum.inl 2)]

private def code174 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 1, 5].get⟩

private def adj174 : Vector (List (Fin 12)) 12 := #v[[2], [3, 5, 6], [0, 6, 7, 11], [1, 4], [3, 5], [1, 4], [1, 2], [2, 8], [7, 9], [8, 10], [9, 11], [2, 10]]

private def witness174 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (5, 2), (3, 2), (6, 2), (7, 4), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled174 : Vector Nat 12 := #v[0, 98, 148, 18, 2, 18, 112, 44, 20, 8, 20, 44]

private def vertices174 : Vector code174.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code174.extra 3))⟩]

private def edges174 : List (code174.Vertex × code174.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code174.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code174.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code174.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code174.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code174.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code174.extra 3))⟩, Sum.inl 2)]

private def code175 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 2, 4].get⟩

private def adj175 : Vector (List (Fin 12)) 12 := #v[[2], [3, 5, 6], [0, 7, 8, 11], [1, 4], [3, 5], [1, 4], [1, 7], [2, 6], [2, 9], [8, 10], [9, 11], [2, 10]]

private def witness175 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled175 : Vector Nat 12 := #v[0, 49, 70, 9, 1, 9, 56, 60, 16, 2, 2, 16]

private def vertices175 : Vector code175.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code175.extra 3))⟩]

private def edges175 : List (code175.Vertex × code175.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code175.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code175.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code175.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code175.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code175.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code175.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code175.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code175.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code175.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code175.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code175.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code175.extra 3))⟩, Sum.inl 2)]

private def code176 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 3, 3, 3].get⟩

private def adj176 : Vector (List (Fin 12)) 12 := #v[[2], [3, 5, 6], [0, 8, 9, 11], [1, 4], [3, 5], [1, 4], [1, 7], [6, 8], [2, 7], [2, 10], [9, 11], [2, 10]]

private def witness176 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (5, 1), (1, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (4, 1), (0, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (2, 2), (6, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(6, 1), (1, 1), (5, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (5, 1), (1, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (6, 2), (2, 2), (7, 2), (8, 4), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (5, 1), (1, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled176 : Vector Nat 12 := #v[0, 98, 126, 18, 2, 18, 112, 120, 120, 18, 2, 18]

private def vertices176 : Vector code176.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code176.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code176.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code176.extra 3))⟩]

private def edges176 : List (code176.Vertex × code176.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code176.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code176.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code176.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code176.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code176.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code176.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code176.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code176.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code176.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code176.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code176.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code176.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code176.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code176.extra 3))⟩, Sum.inl 2)]

private def code177 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 0, 5].get⟩

private def adj177 : Vector (List (Fin 12)) 12 := #v[[2], [2, 3, 6], [0, 1, 7, 11], [1, 4], [3, 5], [4, 6], [1, 5], [2, 8], [7, 9], [8, 10], [9, 11], [2, 10]]

private def witness177 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 2), (4, 2), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled177 : Vector Nat 12 := #v[0, 58, 74, 16, 2, 2, 16, 22, 10, 4, 10, 22]

private def vertices177 : Vector code177.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code177.extra 3))⟩]

private def edges177 : List (code177.Vertex × code177.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code177.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code177.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code177.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code177.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code177.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code177.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code177.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code177.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code177.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code177.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code177.extra 3))⟩, Sum.inl 2)]

private def code178 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 1, 4].get⟩

private def adj178 : Vector (List (Fin 12)) 12 := #v[[2], [3, 6, 7], [0, 6, 8, 11], [1, 4], [3, 5], [4, 7], [1, 2], [1, 5], [2, 9], [8, 10], [9, 11], [2, 10]]

private def witness178 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled178 : Vector Nat 12 := #v[0, 29, 35, 8, 1, 1, 30, 8, 8, 1, 1, 8]

private def vertices178 : Vector code178.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code178.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code178.extra 3))⟩]

private def edges178 : List (code178.Vertex × code178.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code178.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code178.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code178.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code178.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code178.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code178.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code178.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code178.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code178.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code178.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code178.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code178.extra 3))⟩, Sum.inl 2)]

private def code179 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 4, 2, 3].get⟩

private def adj179 : Vector (List (Fin 12)) 12 := #v[[2], [3, 6, 8], [0, 7, 9, 11], [1, 4], [3, 5], [4, 8], [1, 7], [2, 6], [1, 5], [2, 10], [9, 11], [2, 10]]

private def witness179 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(3, 2), (5, 2), (2, 2), (6, 2), (7, 2), (7, 2), (4, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled179 : Vector Nat 12 := #v[0, 58, 63, 16, 2, 2, 60, 60, 16, 9, 1, 9]

private def vertices179 : Vector code179.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code179.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code179.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code179.extra 3))⟩]

private def edges179 : List (code179.Vertex × code179.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code179.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code179.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code179.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code179.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code179.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code179.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code179.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code179.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code179.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code179.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code179.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code179.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code179.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code179.extra 3))⟩, Sum.inl 2)]

private def code180 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 5, 0, 4].get⟩

private def adj180 : Vector (List (Fin 12)) 12 := #v[[2], [2, 3, 11], [0, 1, 7, 10], [1, 4], [3, 5], [4, 6], [5, 11], [2, 8], [7, 9], [8, 10], [2, 9], [1, 6]]

private def witness180 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 2)], #v[(5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1)]]

private def scaled180 : Vector Nat 12 := #v[0, 64, 70, 22, 10, 4, 10, 16, 2, 2, 16, 22]

private def vertices180 : Vector code180.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code180.extra 1))⟩]

private def edges180 : List (code180.Vertex × code180.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code180.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code180.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code180.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code180.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code180.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code180.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code180.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code180.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code180.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code180.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code180.extra 3))⟩, Sum.inl 2)]

private def code181 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 5, 1, 3].get⟩

private def adj181 : Vector (List (Fin 12)) 12 := #v[[2], [3, 6, 11], [0, 6, 8, 10], [1, 4], [3, 5], [4, 7], [1, 2], [5, 11], [2, 9], [8, 10], [2, 9], [1, 7]]

private def witness181 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (2, 1), (3, 2), (2, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 2)], #v[(6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (4, 2), (1, 1), (6, 2), (7, 4), (6, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1)], #v[(3, 2), (4, 2), (2, 2), (5, 2), (6, 2), (7, 4), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2)], #v[(2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1)], #v[(4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1)]]

private def scaled181 : Vector Nat 12 := #v[0, 128, 126, 44, 20, 8, 120, 20, 18, 2, 18, 44]

private def vertices181 : Vector code181.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code181.extra 2))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code181.extra 1))⟩]

private def edges181 : List (code181.Vertex × code181.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code181.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code181.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code181.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code181.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code181.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code181.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code181.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code181.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code181.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code181.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code181.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code181.extra 3))⟩, Sum.inl 2)]

private def code182 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[0, 6, 0, 3].get⟩

private def adj182 : Vector (List (Fin 12)) 12 := #v[[2], [2, 3, 11], [0, 1, 7, 9], [1, 4], [3, 5], [4, 6], [5, 10], [2, 8], [7, 9], [2, 8], [6, 11], [1, 10]]

private def witness182 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 2), (2, 1), (4, 1), (3, 1)], #v[(2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 2), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1)], #v[(5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1)], #v[(5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1), (3, 1)], #v[(3, 2), (3, 2), (2, 2), (4, 2), (5, 2), (6, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 2), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1)], #v[(3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]

private def scaled182 : Vector Nat 12 := #v[0, 66, 63, 26, 16, 6, 6, 9, 1, 9, 16, 26]

private def vertices182 : Vector code182.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code182.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code182.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code182.extra 3))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code182.extra 1))⟩]

private def edges182 : List (code182.Vertex × code182.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨3, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨4, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code182.extra 1))⟩), (Sum.inr ⟨1, (⟨5, by decide⟩ : Fin (code182.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code182.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code182.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code182.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code182.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code182.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code182.extra 3))⟩, Sum.inl 2)]

private def code183 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 0, 5].get⟩

private def adj183 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2, 7, 11], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness183 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (4, 2), (3, 2), (5, 2), (6, 4), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled183 : Vector Nat 12 := #v[0, 40, 98, 160, 18, 2, 18, 44, 20, 8, 20, 44]

private def vertices183 : Vector code183.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code183.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code183.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code183.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code183.extra 3))⟩]

private def edges183 : List (code183.Vertex × code183.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code183.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code183.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code183.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code183.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code183.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code183.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code183.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code183.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code183.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code183.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code183.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code183.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code183.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code183.extra 3))⟩, Sum.inl 2)]

private def code184 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 1, 4].get⟩

private def adj184 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 7, 8, 11], [2, 5], [4, 6], [2, 5], [2, 3], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness184 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled184 : Vector Nat 12 := #v[0, 20, 49, 78, 9, 1, 9, 56, 16, 2, 2, 16]

private def vertices184 : Vector code184.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code184.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code184.extra 3))⟩]

private def edges184 : List (code184.Vertex × code184.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code184.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code184.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code184.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code184.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code184.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code184.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code184.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code184.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code184.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code184.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code184.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code184.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code184.extra 3))⟩, Sum.inl 2)]

private def code185 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[2, 1, 2, 2].get, #v[1, 3, 2, 3].get⟩

private def adj185 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 8, 9, 11], [2, 5], [4, 6], [2, 5], [2, 8], [3, 7], [3, 10], [9, 11], [3, 10]]

private def witness185 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (5, 2), (2, 2), (6, 2), (7, 4), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled185 : Vector Nat 12 := #v[0, 40, 98, 146, 18, 2, 18, 112, 120, 18, 2, 18]

private def vertices185 : Vector code185.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code185.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code185.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code185.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code185.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code185.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code185.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code185.extra 3))⟩]

private def edges185 : List (code185.Vertex × code185.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code185.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code185.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code185.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code185.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code185.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code185.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code185.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code185.extra 1))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code185.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code185.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code185.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code185.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code185.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code185.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code185.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code185.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code185.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[33, 275, 289, 547],
  [33, 276, 288, 547],
  [34, 275, 288, 547],
  [32, 275, 288, 550],
  [32, 275, 289, 549],
  [32, 275, 290, 548],
  [32, 275, 291, 547],
  [32, 276, 288, 549],
  [32, 276, 289, 548],
  [32, 276, 290, 547],
  [32, 277, 288, 548],
  [32, 277, 289, 547],
  [32, 278, 288, 547],
  [33, 275, 288, 549],
  [33, 275, 289, 548],
  [33, 275, 290, 547]]

macro "mostafaReplayOrbit3At170N16" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code170 adj170 witness170 scaled170 4 vertices170 edges170 [33, 275, 289, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code171 adj171 witness171 scaled171 2 vertices171 edges171 [33, 276, 288, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code172 adj172 witness172 scaled172 4 vertices172 edges172 [34, 275, 288, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code173 adj173 witness173 scaled173 2 vertices173 edges173 [32, 275, 288, 550]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code174 adj174 witness174 scaled174 4 vertices174 edges174 [32, 275, 289, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code175 adj175 witness175 scaled175 2 vertices175 edges175 [32, 275, 290, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code176 adj176 witness176 scaled176 4 vertices176 edges176 [32, 275, 291, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code177 adj177 witness177 scaled177 2 vertices177 edges177 [32, 276, 288, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code178 adj178 witness178 scaled178 1 vertices178 edges178 [32, 276, 289, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code179 adj179 witness179 scaled179 2 vertices179 edges179 [32, 276, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code180 adj180 witness180 scaled180 2 vertices180 edges180 [32, 277, 288, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code181 adj181 witness181 scaled181 4 vertices181 edges181 [32, 277, 289, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code182 adj182 witness182 scaled182 2 vertices182 edges182 [32, 278, 288, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code183 adj183 witness183 scaled183 4 vertices183 edges183 [33, 275, 288, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code184 adj184 witness184 scaled184 2 vertices184 edges184 [33, 275, 289, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code185 adj185 witness185 scaled185 4 vertices185 edges185 [33, 275, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At170N16
