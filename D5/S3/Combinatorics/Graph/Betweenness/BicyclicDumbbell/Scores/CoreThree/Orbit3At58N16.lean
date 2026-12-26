/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At58N16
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
namespace Orbit3At58N16

private def code58 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 5, 4].get⟩

private def adj58 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 7, 10, 11], [1, 4], [3, 5], [4, 6], [5, 11], [2, 8], [7, 9], [8, 10], [2, 9], [2, 6]]

private def witness58 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled58 : Vector Nat 12 := #v[0, 21, 34, 9, 4, 3, 7, 8, 1, 1, 8, 12]

private def vertices58 : Vector code58.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code58.extra 2))⟩]

private def edges58 : List (code58.Vertex × code58.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code58.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code58.extra 3))⟩, Sum.inl 2)]

private def code59 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 0, 6, 3].get⟩

private def adj59 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 7, 9, 11], [1, 4], [3, 5], [4, 6], [5, 10], [2, 8], [7, 9], [2, 8], [6, 11], [2, 10]]

private def witness59 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 2), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled59 : Vector Nat 12 := #v[0, 88, 126, 46, 30, 20, 24, 18, 2, 18, 38, 54]

private def vertices59 : Vector code59.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code59.extra 2))⟩]

private def edges59 : List (code59.Vertex × code59.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code59.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code59.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code59.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code59.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code59.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code59.extra 3))⟩, Sum.inl 2)]

private def code60 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 1, 7].get⟩

private def adj60 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 4], [3, 4, 5, 11], [1, 2], [1, 2], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]

private def witness60 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2), (3, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 4), (6, 4), (4, 2), (5, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled60 : Vector Nat 12 := #v[0, 42, 132, 32, 32, 58, 42, 26, 18, 26, 42, 58]

private def vertices60 : Vector code60.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code60.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code60.extra 3))⟩]

private def edges60 : List (code60.Vertex × code60.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code60.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code60.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code60.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code60.extra 3))⟩, Sum.inl 2)]

private def code61 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 2, 6].get⟩

private def adj61 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 4], [3, 5, 6, 11], [1, 2], [1, 5], [2, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [2, 10]]

private def witness61 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled61 : Vector Nat 12 := #v[0, 11, 34, 14, 2, 7, 13, 8, 3, 3, 8, 13]

private def vertices61 : Vector code61.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code61.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code61.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code61.extra 3))⟩]

private def edges61 : List (code61.Vertex × code61.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code61.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code61.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code61.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code61.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code61.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code61.extra 3))⟩, Sum.inl 2)]

private def code62 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 3, 5].get⟩

private def adj62 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 4], [3, 6, 7, 11], [1, 2], [1, 5], [4, 6], [2, 5], [2, 8], [7, 9], [8, 10], [9, 11], [2, 10]]

private def witness62 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (6, 4), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled62 : Vector Nat 12 := #v[0, 58, 138, 64, 14, 20, 38, 44, 20, 8, 20, 44]

private def vertices62 : Vector code62.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code62.extra 3))⟩]

private def edges62 : List (code62.Vertex × code62.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code62.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code62.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code62.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code62.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inl 2)]

private def code63 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 4, 4].get⟩

private def adj63 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 4], [3, 7, 8, 11], [1, 2], [1, 5], [4, 6], [5, 7], [2, 6], [2, 9], [8, 10], [9, 11], [2, 10]]

private def witness63 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled63 : Vector Nat 12 := #v[0, 17, 33, 17, 5, 4, 7, 11, 8, 1, 1, 8]

private def vertices63 : Vector code63.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code63.extra 3))⟩]

private def edges63 : List (code63.Vertex × code63.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code63.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code63.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code63.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code63.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code63.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inl 2)]

private def code64 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 1, 5, 3].get⟩

private def adj64 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 4], [3, 8, 10, 11], [1, 2], [1, 5], [4, 6], [5, 7], [6, 11], [2, 9], [8, 10], [2, 9], [2, 7]]

private def witness64 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 4), (5, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (5, 2), (6, 4), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled64 : Vector Nat 12 := #v[0, 76, 122, 70, 34, 24, 26, 36, 18, 2, 18, 50]

private def vertices64 : Vector code64.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code64.extra 2))⟩]

private def edges64 : List (code64.Vertex × code64.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code64.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code64.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code64.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code64.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code64.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inl 2)]

private def code65 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 2, 5].get⟩

private def adj65 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [4, 6, 7, 11], [1, 4], [2, 3], [1, 6], [2, 5], [2, 8], [7, 9], [8, 10], [9, 11], [2, 10]]

private def witness65 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 4), (6, 4), (3, 2), (5, 2), (4, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled65 : Vector Nat 12 := #v[0, 48, 136, 34, 50, 34, 50, 44, 20, 8, 20, 44]

private def vertices65 : Vector code65.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code65.extra 3))⟩]

private def edges65 : List (code65.Vertex × code65.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code65.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code65.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code65.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code65.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inl 2)]

private def code66 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 3, 4].get⟩

private def adj66 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [4, 7, 8, 11], [1, 4], [2, 3], [1, 6], [5, 7], [2, 6], [2, 9], [8, 10], [9, 11], [2, 10]]

private def witness66 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled66 : Vector Nat 12 := #v[0, 13, 32, 13, 16, 5, 8, 11, 8, 1, 1, 8]

private def vertices66 : Vector code66.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code66.extra 3))⟩]

private def edges66 : List (code66.Vertex × code66.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code66.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code66.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code66.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code66.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code66.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code66.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code66.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code66.extra 3))⟩, Sum.inl 2)]

private def code67 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 4, 3].get⟩

private def adj67 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 5], [4, 8, 9, 11], [1, 4], [2, 3], [1, 6], [5, 7], [6, 8], [2, 7], [2, 10], [9, 11], [2, 10]]

private def witness67 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (3, 2), (6, 4), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled67 : Vector Nat 12 := #v[0, 64, 118, 58, 66, 28, 30, 38, 48, 18, 2, 18]

private def vertices67 : Vector code67.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code67.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code67.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code67.extra 3))⟩]

private def edges67 : List (code67.Vertex × code67.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code67.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code67.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code67.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code67.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code67.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code67.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code67.extra 3))⟩, Sum.inl 2)]

private def code68 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 3, 3, 3].get⟩

private def adj68 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3, 6], [5, 8, 9, 11], [1, 4], [3, 5], [2, 4], [1, 7], [6, 8], [2, 7], [2, 10], [9, 11], [2, 10]]

private def witness68 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 2), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (7, 4), (6, 2)], #v[(1, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 4), (6, 4), (2, 2), (5, 2), (4, 2), (3, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled68 : Vector Nat 12 := #v[0, 58, 116, 40, 48, 56, 40, 48, 56, 18, 2, 18]

private def vertices68 : Vector code68.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code68.extra 3))⟩]

private def edges68 : List (code68.Vertex × code68.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code68.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code68.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code68.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code68.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inl 2)]

private def code69 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 2, 6].get⟩

private def adj69 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6, 11], [2, 5], [3, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness69 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (5, 2), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled69 : Vector Nat 12 := #v[0, 20, 43, 69, 3, 7, 26, 16, 6, 6, 16, 26]

private def vertices69 : Vector code69.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code69.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code69.extra 3))⟩]

private def edges69 : List (code69.Vertex × code69.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code69.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code69.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inl 2)]

private def code70 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 3, 5].get⟩

private def adj70 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 6, 7, 11], [2, 5], [4, 6], [3, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness70 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (5, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled70 : Vector Nat 12 := #v[0, 20, 48, 70, 6, 2, 12, 22, 10, 4, 10, 22]

private def vertices70 : Vector code70.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code70.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code70.extra 3))⟩]

private def edges70 : List (code70.Vertex × code70.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code70.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code70.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code70.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code70.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code70.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code70.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code70.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code70.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code70.extra 3))⟩, Sum.inl 2)]

private def code71 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 4, 4].get⟩

private def adj71 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 7, 8, 11], [2, 5], [4, 6], [5, 7], [3, 6], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness71 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled71 : Vector Nat 12 := #v[0, 20, 52, 68, 14, 6, 8, 18, 16, 2, 2, 16]

private def vertices71 : Vector code71.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code71.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code71.extra 3))⟩]

private def edges71 : List (code71.Vertex × code71.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code71.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code71.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code71.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code71.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code71.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code71.extra 3))⟩, Sum.inl 2)]

private def code72 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 5, 3].get⟩

private def adj72 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 3, 4], [2, 8, 10, 11], [2, 5], [4, 6], [5, 7], [6, 11], [3, 9], [8, 10], [3, 9], [3, 7]]

private def witness72 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (5, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled72 : Vector Nat 12 := #v[0, 20, 54, 63, 20, 10, 6, 12, 9, 1, 9, 22]

private def vertices72 : Vector code72.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code72.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code72.extra 2))⟩]

private def edges72 : List (code72.Vertex × code72.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code72.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code72.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code72.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code72.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code72.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code72.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code72.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code72.extra 3))⟩, Sum.inl 2)]

private def code73 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 1, 6].get⟩

private def adj73 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 5], [4, 5, 6, 11], [2, 3], [2, 3], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness73 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (6, 2), (6, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (5, 2), (5, 2), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled73 : Vector Nat 12 := #v[0, 20, 37, 67, 21, 21, 26, 16, 6, 6, 16, 26]

private def vertices73 : Vector code73.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code73.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code73.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code73.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code73.extra 3))⟩]

private def edges73 : List (code73.Vertex × code73.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code73.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code73.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code73.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code73.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code73.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code73.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code73.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code73.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[16, 288, 293, 548],
  [16, 288, 294, 547],
  [16, 289, 289, 551],
  [16, 289, 290, 550],
  [16, 289, 291, 549],
  [16, 289, 292, 548],
  [16, 289, 293, 547],
  [16, 290, 290, 549],
  [16, 290, 291, 548],
  [16, 290, 292, 547],
  [16, 291, 291, 547],
  [17, 288, 290, 550],
  [17, 288, 291, 549],
  [17, 288, 292, 548],
  [17, 288, 293, 547],
  [17, 289, 289, 550]]

macro "mostafaReplayOrbit3At58N16" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code58 adj58 witness58 scaled58 1 vertices58 edges58 [16, 288, 293, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code59 adj59 witness59 scaled59 4 vertices59 edges59 [16, 288, 294, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code60 adj60 witness60 scaled60 4 vertices60 edges60 [16, 289, 289, 551]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code61 adj61 witness61 scaled61 1 vertices61 edges61 [16, 289, 290, 550]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code62 adj62 witness62 scaled62 4 vertices62 edges62 [16, 289, 291, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code63 adj63 witness63 scaled63 1 vertices63 edges63 [16, 289, 292, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code64 adj64 witness64 scaled64 4 vertices64 edges64 [16, 289, 293, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code65 adj65 witness65 scaled65 4 vertices65 edges65 [16, 290, 290, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code66 adj66 witness66 scaled66 1 vertices66 edges66 [16, 290, 291, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code67 adj67 witness67 scaled67 4 vertices67 edges67 [16, 290, 292, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code68 adj68 witness68 scaled68 4 vertices68 edges68 [16, 291, 291, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code69 adj69 witness69 scaled69 2 vertices69 edges69 [17, 288, 290, 550]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code70 adj70 witness70 scaled70 2 vertices70 edges70 [17, 288, 291, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code71 adj71 witness71 scaled71 2 vertices71 edges71 [17, 288, 292, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code72 adj72 witness72 scaled72 2 vertices72 edges72 [17, 288, 293, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code73 adj73 witness73 scaled73 2 vertices73 edges73 [17, 289, 289, 550]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At58N16
