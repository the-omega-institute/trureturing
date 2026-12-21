/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At58N16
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
namespace Orbit5At58N16

private def code58 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 0, 3, 0, 1, 1].get⟩

private def adj58 : Vector (List (Fin 10)) 10 := #v[[2], [4], [0, 4, 5], [7, 8, 9], [1, 2, 8, 9], [2, 6], [5, 7], [3, 6], [3, 4], [3, 4]]

private def witness58 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 2), (3, 2), (3, 2), (0, 1), (2, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (4, 2), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled58 : Vector Nat 10 := #v[0, 0, 28, 13, 33, 12, 8, 8, 6, 6]

private def vertices58 : Vector code58.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code58.extra 5))⟩]

private def edges58 : List (code58.Vertex × code58.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code58.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code58.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code58.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code58.extra 5))⟩, Sum.inl 4)]

private def code59 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 0, 0, 0, 4].get⟩

private def adj59 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 5], [2, 5, 6], [2, 3, 4, 9], [4, 7], [6, 8], [7, 9], [5, 8]]

private def witness59 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (5, 2), (3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled59 : Vector Nat 10 := #v[0, 0, 16, 16, 18, 40, 10, 4, 6, 14]

private def vertices59 : Vector code59.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code59.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code59.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code59.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code59.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code59.extra 5))⟩]

private def edges59 : List (code59.Vertex × code59.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code59.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code59.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code59.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code59.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code59.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code59.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code59.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code59.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code59.extra 5))⟩), (Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code59.extra 5))⟩, Sum.inl 4)]

private def code60 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 0, 0, 1, 3].get⟩

private def adj60 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 5], [2, 6, 7], [2, 3, 6, 9], [4, 5], [4, 8], [7, 9], [5, 8]]

private def witness60 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (5, 3), (2, 1), (4, 3), (1, 1), (3, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 3), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled60 : Vector Nat 10 := #v[0, 0, 65, 48, 45, 121, 17, 17, 14, 33]

private def vertices60 : Vector code60.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code60.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code60.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code60.extra 5))⟩]

private def edges60 : List (code60.Vertex × code60.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code60.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code60.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code60.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code60.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code60.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code60.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code60.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code60.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code60.extra 5))⟩, Sum.inl 4)]

private def code61 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 0, 0, 2, 2].get⟩

private def adj61 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 5], [2, 6, 8], [2, 3, 7, 9], [4, 7], [5, 6], [4, 9], [5, 8]]

private def witness61 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled61 : Vector Nat 10 := #v[0, 0, 22, 16, 12, 40, 3, 7, 3, 7]

private def vertices61 : Vector code61.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code61.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code61.extra 5))⟩]

private def edges61 : List (code61.Vertex × code61.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code61.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code61.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code61.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code61.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code61.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code61.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code61.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code61.extra 5))⟩, Sum.inl 4)]

private def code62 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 0, 1, 0, 3].get⟩

private def adj62 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 5, 7], [3, 4, 6, 9], [2, 5], [4, 8], [7, 9], [5, 8]]

private def witness62 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(3, 2), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled62 : Vector Nat 10 := #v[0, 0, 18, 16, 24, 40, 8, 6, 2, 8]

private def vertices62 : Vector code62.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code62.extra 5))⟩]

private def edges62 : List (code62.Vertex × code62.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code62.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code62.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code62.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code62.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code62.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code62.extra 5))⟩, Sum.inl 4)]

private def code63 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 0, 1, 1, 2].get⟩

private def adj63 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 7, 8], [3, 6, 7, 9], [2, 5], [4, 5], [4, 9], [5, 8]]

private def witness63 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled63 : Vector Nat 10 := #v[0, 0, 19, 16, 13, 37, 14, 6, 4, 7]

private def vertices63 : Vector code63.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code63.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code63.extra 5))⟩]

private def edges63 : List (code63.Vertex × code63.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code63.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code63.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code63.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code63.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code63.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code63.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code63.extra 5))⟩, Sum.inl 4)]

private def code64 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 0, 2, 0, 2].get⟩

private def adj64 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 5, 8], [3, 4, 7, 9], [2, 7], [5, 6], [4, 9], [5, 8]]

private def witness64 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 2), (3, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled64 : Vector Nat 10 := #v[0, 0, 20, 16, 26, 39, 4, 8, 3, 4]

private def vertices64 : Vector code64.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code64.extra 5))⟩]

private def edges64 : List (code64.Vertex × code64.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code64.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code64.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code64.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code64.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code64.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code64.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code64.extra 5))⟩, Sum.inl 4)]

private def code65 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 0, 2, 1, 1].get⟩

private def adj65 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 8, 9], [3, 7, 8, 9], [2, 7], [5, 6], [4, 5], [4, 5]]

private def witness65 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (6, 3), (1, 1), (5, 3), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(6, 3), (0, 1), (5, 3), (1, 1), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1)], #v[(1, 1), (5, 3), (0, 1), (4, 3), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(5, 3), (1, 1), (4, 3), (0, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (2, 1), (3, 3), (1, 1), (1, 1)], #v[(4, 3), (2, 1), (3, 3), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (3, 3), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2), (0, 1)]]

private def scaled65 : Vector Nat 10 := #v[0, 0, 62, 48, 57, 109, 26, 36, 23, 23]

private def vertices65 : Vector code65.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code65.extra 5))⟩]

private def edges65 : List (code65.Vertex × code65.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code65.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code65.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code65.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code65.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code65.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code65.extra 5))⟩, Sum.inl 4)]

private def code66 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 1, 0, 0, 3].get⟩

private def adj66 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 5], [5, 6, 7], [2, 3, 4, 9], [2, 4], [4, 8], [7, 9], [5, 8]]

private def witness66 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (4, 2), (4, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 2), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 2)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled66 : Vector Nat 10 := #v[0, 0, 20, 16, 18, 44, 4, 4, 2, 10]

private def vertices66 : Vector code66.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code66.extra 5))⟩]

private def edges66 : List (code66.Vertex × code66.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code66.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code66.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code66.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code66.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code66.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code66.extra 5))⟩, Sum.inl 4)]

private def code67 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 1, 0, 1, 2].get⟩

private def adj67 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 5], [6, 7, 8], [2, 3, 7, 9], [2, 4], [4, 5], [4, 9], [5, 8]]

private def witness67 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled67 : Vector Nat 10 := #v[0, 0, 23, 16, 9, 41, 6, 6, 3, 8]

private def vertices67 : Vector code67.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code67.extra 5))⟩]

private def edges67 : List (code67.Vertex × code67.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code67.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code67.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code67.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code67.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code67.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code67.extra 5))⟩, Sum.inl 4)]

private def code68 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 1, 1, 0, 2].get⟩

private def adj68 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [5, 6, 8], [3, 4, 7, 9], [2, 4], [2, 5], [4, 9], [5, 8]]

private def witness68 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 2), (3, 1), (3, 2), (1, 1), (2, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled68 : Vector Nat 10 := #v[0, 0, 18, 16, 18, 40, 8, 16, 2, 4]

private def vertices68 : Vector code68.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code68.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code68.extra 5))⟩]

private def edges68 : List (code68.Vertex × code68.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code68.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code68.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code68.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code68.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code68.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code68.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code68.extra 5))⟩, Sum.inl 4)]

private def code69 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 1, 1, 1, 1].get⟩

private def adj69 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 6, 7], [1, 5], [6, 8, 9], [3, 7, 8, 9], [2, 4], [2, 5], [4, 5], [4, 5]]

private def witness69 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (4, 2), (2, 1), (5, 3), (3, 1), (3, 1), (3, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 2)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (1, 1), (4, 3), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (0, 1), (2, 2), (1, 1), (3, 3), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (0, 1), (3, 3), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (5, 3), (1, 1), (4, 3), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (3, 3), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 2), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled69 : Vector Nat 10 := #v[0, 0, 62, 48, 39, 115, 26, 54, 17, 17]

private def vertices69 : Vector code69.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code69.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code69.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code69.extra 5))⟩]

private def edges69 : List (code69.Vertex × code69.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code69.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code69.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code69.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code69.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code69.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code69.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code69.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code69.extra 5))⟩, Sum.inl 4)]

private def code70 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 2, 0, 0, 2].get⟩

private def adj70 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 5], [5, 7, 8], [2, 3, 4, 9], [2, 7], [4, 6], [4, 9], [5, 8]]

private def witness70 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 2), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 2), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2)], #v[(4, 2), (4, 2), (3, 2), (3, 2), (1, 1), (2, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (2, 2), (1, 1), (3, 1), (3, 2), (1, 1), (0, 1)]]

private def scaled70 : Vector Nat 10 := #v[0, 0, 24, 16, 17, 44, 4, 4, 2, 5]

private def vertices70 : Vector code70.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code70.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code70.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code70.extra 5))⟩]

private def edges70 : List (code70.Vertex × code70.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code70.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code70.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code70.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code70.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code70.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code70.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code70.extra 5))⟩, Sum.inl 4)]

private def code71 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 1, 2, 0, 1, 1].get⟩

private def adj71 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 5], [7, 8, 9], [2, 3, 8, 9], [2, 7], [4, 6], [4, 5], [4, 5]]

private def witness71 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (4, 3), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (3, 3), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(4, 3), (4, 2), (3, 3), (3, 2), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 3), (1, 1), (1, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(3, 1), (5, 3), (2, 1), (4, 3), (1, 1), (3, 3), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2), (0, 1)]]

private def scaled71 : Vector Nat 10 := #v[0, 0, 78, 48, 33, 125, 22, 16, 19, 19]

private def vertices71 : Vector code71.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code71.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code71.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code71.extra 5))⟩]

private def edges71 : List (code71.Vertex × code71.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code71.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code71.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code71.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code71.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code71.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code71.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code71.extra 5))⟩, Sum.inl 4)]

private def code72 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 2, 0, 0, 0, 3].get⟩

private def adj72 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 6, 7], [3, 6], [2, 4, 5, 9], [4, 8], [7, 9], [6, 8]]

private def witness72 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (5, 1), (3, 2), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled72 : Vector Nat 10 := #v[0, 0, 16, 16, 14, 28, 44, 4, 2, 10]

private def vertices72 : Vector code72.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code72.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code72.extra 1))⟩, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code72.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code72.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code72.extra 5))⟩]

private def edges72 : List (code72.Vertex × code72.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code72.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code72.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code72.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code72.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code72.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code72.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code72.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code72.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code72.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code72.extra 5))⟩, Sum.inl 4)]

private def code73 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[0, 2, 0, 0, 1, 2].get⟩

private def adj73 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 7, 8], [3, 6], [2, 5, 7, 9], [4, 6], [4, 9], [6, 8]]

private def witness73 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(2, 1), (5, 2), (1, 1), (4, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled73 : Vector Nat 10 := #v[0, 0, 20, 16, 8, 28, 44, 4, 2, 8]

private def vertices73 : Vector code73.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code73.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code73.extra 1))⟩, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code73.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code73.extra 5))⟩]

private def edges73 : List (code73.Vertex × code73.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code73.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code73.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code73.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code73.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code73.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code73.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code73.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code73.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code73.extra 5))⟩, Sum.inl 4)]

def keys : List (List ℕ) := [[32, 320, 563, 576, 833, 833],
  [32, 321, 560, 576, 832, 836],
  [32, 321, 560, 576, 833, 835],
  [32, 321, 560, 576, 834, 834],
  [32, 321, 560, 577, 832, 835],
  [32, 321, 560, 577, 833, 834],
  [32, 321, 560, 578, 832, 834],
  [32, 321, 560, 578, 833, 833],
  [32, 321, 561, 576, 832, 835],
  [32, 321, 561, 576, 833, 834],
  [32, 321, 561, 577, 832, 834],
  [32, 321, 561, 577, 833, 833],
  [32, 321, 562, 576, 832, 834],
  [32, 321, 562, 576, 833, 833],
  [32, 322, 560, 576, 832, 835],
  [32, 322, 560, 576, 833, 834]]

macro "mostafaReplayOrbit5At58N16" : term =>
  `(show MostafaFinal.ScoresOn 5 keys from
      MostafaFourCore.scoresOn_cons_of_compact code58 adj58 witness58 scaled58 2 vertices58 edges58 [32, 320, 563, 576, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code59 adj59 witness59 scaled59 2 vertices59 edges59 [32, 321, 560, 576, 832, 836]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code60 adj60 witness60 scaled60 6 vertices60 edges60 [32, 321, 560, 576, 833, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code61 adj61 witness61 scaled61 2 vertices61 edges61 [32, 321, 560, 576, 834, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code62 adj62 witness62 scaled62 2 vertices62 edges62 [32, 321, 560, 577, 832, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code63 adj63 witness63 scaled63 2 vertices63 edges63 [32, 321, 560, 577, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code64 adj64 witness64 scaled64 2 vertices64 edges64 [32, 321, 560, 578, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code65 adj65 witness65 scaled65 6 vertices65 edges65 [32, 321, 560, 578, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code66 adj66 witness66 scaled66 2 vertices66 edges66 [32, 321, 561, 576, 832, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code67 adj67 witness67 scaled67 2 vertices67 edges67 [32, 321, 561, 576, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code68 adj68 witness68 scaled68 2 vertices68 edges68 [32, 321, 561, 577, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code69 adj69 witness69 scaled69 6 vertices69 edges69 [32, 321, 561, 577, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code70 adj70 witness70 scaled70 2 vertices70 edges70 [32, 321, 562, 576, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code71 adj71 witness71 scaled71 6 vertices71 edges71 [32, 321, 562, 576, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code72 adj72 witness72 scaled72 2 vertices72 edges72 [32, 322, 560, 576, 832, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code73 adj73 witness73 scaled73 2 vertices73 edges73 [32, 322, 560, 576, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 5))

end Orbit5At58N16
