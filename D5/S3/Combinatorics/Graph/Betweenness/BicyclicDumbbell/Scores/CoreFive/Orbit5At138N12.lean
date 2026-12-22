/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At138N12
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
namespace Orbit5At138N12

private def code138 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 2, 0, 2, 0, 1].get⟩

private def adj138 : Vector (List (Fin 10)) 10 := #v[[6], [3], [4, 6, 7], [1, 5], [2, 8, 9], [3, 6], [0, 2, 5, 9], [2, 8], [4, 7], [4, 6]]

private def witness138 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 3), (2, 1)], #v[(4, 1), (0, 1), (4, 1), (1, 1), (5, 2), (2, 1), (3, 1), (5, 1), (6, 3), (4, 1)], #v[(2, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(3, 1), (1, 1), (3, 1), (0, 1), (4, 2), (1, 1), (2, 1), (4, 1), (5, 3), (3, 1)], #v[(3, 2), (5, 2), (1, 1), (4, 2), (0, 1), (3, 2), (2, 2), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 3), (2, 1)], #v[(1, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (2, 1), (3, 3), (1, 1)], #v[(3, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 3)], #v[(4, 3), (6, 3), (2, 2), (5, 3), (1, 1), (4, 3), (3, 3), (1, 1), (0, 1), (2, 1)], #v[(2, 1), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (3, 3), (2, 1), (0, 1)]]

private def scaled138 : Vector Nat 10 := #v[0, 0, 72, 48, 36, 84, 143, 13, 5, 25]

private def vertices138 : Vector code138.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code138.extra 5))⟩]

private def edges138 : List (code138.Vertex × code138.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code138.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code138.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code138.extra 5))⟩, Sum.inl 4)]

private def code139 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 2, 0, 3, 0, 0].get⟩

private def adj139 : Vector (List (Fin 10)) 10 := #v[[6], [3], [4, 6, 7], [1, 5], [2, 6, 9], [3, 6], [0, 2, 4, 5], [2, 8], [7, 9], [4, 8]]

private def witness139 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 2), (6, 2), (2, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled139 : Vector Nat 10 := #v[0, 0, 17, 16, 17, 28, 46, 7, 2, 7]

private def vertices139 : Vector code139.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code139.extra 3))⟩]

private def edges139 : List (code139.Vertex × code139.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code139.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code139.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code139.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code139.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

private def code140 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 2, 1, 1, 0, 1].get⟩

private def adj140 : Vector (List (Fin 10)) 10 := #v[[6], [3], [6, 7, 8], [1, 5], [7, 8, 9], [3, 6], [0, 2, 5, 9], [2, 4], [2, 4], [4, 6]]

private def witness140 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2), (2, 1)], #v[(3, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1), (2, 1)], #v[(2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled140 : Vector Nat 10 := #v[0, 0, 21, 16, 5, 28, 48, 1, 1, 10]

private def vertices140 : Vector code140.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code140.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code140.extra 5))⟩]

private def edges140 : List (code140.Vertex × code140.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code140.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code140.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code140.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code140.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code140.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code140.extra 5))⟩, Sum.inl 4)]

private def code141 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 2, 1, 2, 0, 0].get⟩

private def adj141 : Vector (List (Fin 10)) 10 := #v[[6], [3], [6, 7, 8], [1, 5], [6, 7, 9], [3, 6], [0, 2, 4, 5], [2, 4], [2, 9], [4, 8]]

private def witness141 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(2, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(2, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (2, 1)], #v[(3, 2), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled141 : Vector Nat 10 := #v[0, 0, 17, 16, 17, 28, 47, 1, 2, 2]

private def vertices141 : Vector code141.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code141.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code141.extra 1))⟩, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code141.extra 3))⟩]

private def edges141 : List (code141.Vertex × code141.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code141.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code141.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code141.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code141.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code141.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code141.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code141.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code141.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

private def code142 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 3, 0, 2, 0, 0].get⟩

private def adj142 : Vector (List (Fin 10)) 10 := #v[[6], [3], [4, 6, 8], [1, 5], [2, 6, 9], [3, 7], [0, 2, 4, 7], [5, 6], [2, 9], [4, 8]]

private def witness142 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 1), (6, 1)], #v[(2, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (5, 1)], #v[(2, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 1), (4, 1)], #v[(1, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(3, 1), (6, 1), (1, 1), (5, 1), (2, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(3, 1), (6, 1), (2, 2), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled142 : Vector Nat 10 := #v[0, 0, 13, 16, 13, 28, 48, 36, 1, 1]

private def vertices142 : Vector code142.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code142.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code142.extra 1))⟩, Sum.inl 4, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code142.extra 1))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code142.extra 3))⟩]

private def edges142 : List (code142.Vertex × code142.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code142.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code142.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code142.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code142.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code142.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code142.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code142.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code142.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

private def code143 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[0, 3, 1, 1, 0, 0].get⟩

private def adj143 : Vector (List (Fin 10)) 10 := #v[[6], [3], [6, 8, 9], [1, 5], [6, 8, 9], [3, 7], [0, 2, 4, 7], [5, 6], [2, 4], [2, 4]]

private def witness143 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (3, 2)], #v[(5, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 2), (6, 2)], #v[(2, 1), (5, 1), (0, 1), (4, 1), (2, 3), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (5, 2)], #v[(2, 1), (5, 1), (2, 3), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (4, 2)], #v[(1, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (2, 2)], #v[(2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (3, 2)], #v[(3, 2), (6, 2), (1, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (0, 1), (2, 2)], #v[(3, 2), (6, 2), (1, 1), (5, 2), (1, 1), (4, 2), (2, 2), (3, 2), (2, 2), (0, 1)]]

private def scaled143 : Vector Nat 10 := #v[0, 0, 39, 48, 39, 84, 146, 108, 2, 2]

private def vertices143 : Vector code143.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inl 4, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩]

private def edges143 : List (code143.Vertex × code143.Vertex) := [(Sum.inl 0, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code143.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code143.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code143.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code143.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code143.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code143.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

private def code144 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[1, 1, 0, 2, 0, 1].get⟩

private def adj144 : Vector (List (Fin 10)) 10 := #v[[1], [0, 6], [4], [5, 6, 7], [2, 6], [3, 8, 9], [1, 3, 4, 9], [3, 8], [5, 7], [5, 6]]

private def witness144 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (4, 1), (5, 3), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 3), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (4, 1), (5, 3), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (3, 1), (4, 3), (2, 1)], #v[(4, 2), (3, 2), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 3), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (3, 3)], #v[(5, 3), (4, 3), (5, 3), (2, 2), (4, 3), (1, 1), (3, 3), (1, 1), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (3, 3), (2, 1), (0, 1)]]

private def scaled144 : Vector Nat 10 := #v[0, 48, 0, 72, 48, 36, 149, 13, 5, 25]

private def vertices144 : Vector code144.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code144.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code144.extra 5))⟩]

private def edges144 : List (code144.Vertex × code144.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code144.extra 0))⟩, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code144.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code144.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code144.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code144.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code144.extra 5))⟩, Sum.inl 4)]

private def code145 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[1, 1, 0, 3, 0, 0].get⟩

private def adj145 : Vector (List (Fin 10)) 10 := #v[[1], [0, 6], [4], [5, 6, 7], [2, 6], [3, 6, 9], [1, 3, 4, 5], [3, 8], [7, 9], [5, 8]]

private def witness145 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (5, 2), (2, 1), (4, 2), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled145 : Vector Nat 10 := #v[0, 16, 0, 17, 16, 17, 48, 7, 2, 7]

private def vertices145 : Vector code145.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code145.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code145.extra 3))⟩]

private def edges145 : List (code145.Vertex × code145.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code145.extra 0))⟩, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code145.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code145.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code145.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code145.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code145.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code145.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

private def code146 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[1, 1, 1, 1, 0, 1].get⟩

private def adj146 : Vector (List (Fin 10)) 10 := #v[[1], [0, 6], [4], [6, 7, 8], [2, 6], [7, 8, 9], [1, 3, 4, 9], [3, 5], [3, 5], [5, 6]]

private def witness146 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1)]]

private def scaled146 : Vector Nat 10 := #v[0, 16, 0, 21, 16, 5, 50, 1, 1, 10]

private def vertices146 : Vector code146.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code146.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code146.extra 5))⟩]

private def edges146 : List (code146.Vertex × code146.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code146.extra 0))⟩, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code146.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code146.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code146.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code146.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code146.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code146.extra 5))⟩, Sum.inl 4)]

private def code147 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[1, 1, 1, 2, 0, 0].get⟩

private def adj147 : Vector (List (Fin 10)) 10 := #v[[1], [0, 6], [4], [6, 7, 8], [2, 6], [6, 7, 9], [1, 3, 4, 5], [3, 5], [3, 9], [5, 8]]

private def witness147 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 2), (3, 2), (4, 2), (1, 1), (3, 2), (1, 1), (2, 2), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled147 : Vector Nat 10 := #v[0, 16, 0, 17, 16, 17, 49, 1, 2, 2]

private def vertices147 : Vector code147.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code147.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩]

private def edges147 : List (code147.Vertex × code147.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code147.extra 0))⟩, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code147.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code147.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code147.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code147.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

private def code148 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[1, 2, 0, 2, 0, 0].get⟩

private def adj148 : Vector (List (Fin 10)) 10 := #v[[1], [0, 7], [4], [5, 7, 8], [2, 6], [3, 7, 9], [4, 7], [1, 3, 5, 6], [3, 9], [5, 8]]

private def witness148 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (2, 2), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled148 : Vector Nat 10 := #v[0, 16, 0, 13, 16, 13, 28, 52, 1, 1]

private def vertices148 : Vector code148.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code148.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code148.extra 1))⟩, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code148.extra 3))⟩]

private def edges148 : List (code148.Vertex × code148.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code148.extra 0))⟩, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code148.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code148.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code148.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code148.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code148.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code148.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code148.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

private def code149 : Code 5 6 := ⟨#v[0, 1, 2, 2, 2, 3].get, #v[4, 4, 3, 3, 4, 4].get, #v[1, 2, 1, 1, 0, 0].get⟩

private def adj149 : Vector (List (Fin 10)) 10 := #v[[1], [0, 7], [4], [7, 8, 9], [2, 6], [7, 8, 9], [4, 7], [1, 3, 5, 6], [3, 5], [3, 5]]

private def witness149 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 2)], #v[(1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2)], #v[(5, 1), (4, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (0, 1), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(3, 1), (2, 1), (4, 1), (2, 3), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 2)], #v[(4, 2), (3, 2), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (2, 2)], #v[(4, 2), (3, 2), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2), (2, 2), (2, 2), (0, 1)]]

private def scaled149 : Vector Nat 10 := #v[0, 48, 0, 39, 48, 39, 84, 158, 2, 2]

private def vertices149 : Vector code149.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code149.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code149.extra 1))⟩, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩]

private def edges149 : List (code149.Vertex × code149.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code149.extra 0))⟩, Sum.inl 4), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code149.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code149.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code149.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code149.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code149.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code149.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4)]

def keys : List (List ℕ) := [[64, 322, 560, 562, 576, 833],
  [64, 322, 560, 563, 576, 832],
  [64, 322, 561, 561, 576, 833],
  [64, 322, 561, 562, 576, 832],
  [64, 323, 560, 562, 576, 832],
  [64, 323, 561, 561, 576, 832],
  [65, 321, 560, 562, 576, 833],
  [65, 321, 560, 563, 576, 832],
  [65, 321, 561, 561, 576, 833],
  [65, 321, 561, 562, 576, 832],
  [65, 322, 560, 562, 576, 832],
  [65, 322, 561, 561, 576, 832]]

macro "mostafaReplayOrbit5At138N12" : term =>
  `(show MostafaFinal.ScoresOn 5 keys from
      MostafaFourCore.scoresOn_cons_of_compact code138 adj138 witness138 scaled138 6 vertices138 edges138 [64, 322, 560, 562, 576, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code139 adj139 witness139 scaled139 2 vertices139 edges139 [64, 322, 560, 563, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code140 adj140 witness140 scaled140 2 vertices140 edges140 [64, 322, 561, 561, 576, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code141 adj141 witness141 scaled141 2 vertices141 edges141 [64, 322, 561, 562, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code142 adj142 witness142 scaled142 2 vertices142 edges142 [64, 323, 560, 562, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code143 adj143 witness143 scaled143 6 vertices143 edges143 [64, 323, 561, 561, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code144 adj144 witness144 scaled144 6 vertices144 edges144 [65, 321, 560, 562, 576, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code145 adj145 witness145 scaled145 2 vertices145 edges145 [65, 321, 560, 563, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code146 adj146 witness146 scaled146 2 vertices146 edges146 [65, 321, 561, 561, 576, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code147 adj147 witness147 scaled147 2 vertices147 edges147 [65, 321, 561, 562, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code148 adj148 witness148 scaled148 2 vertices148 edges148 [65, 322, 560, 562, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code149 adj149 witness149 scaled149 6 vertices149 edges149 [65, 322, 561, 561, 576, 832]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 5))

end Orbit5At138N12
