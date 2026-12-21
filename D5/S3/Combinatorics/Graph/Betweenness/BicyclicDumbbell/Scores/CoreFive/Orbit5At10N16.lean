/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At10N16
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
namespace Orbit5At10N16

private def code10 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 1, 1, 1, 1, 1].get⟩

private def adj10 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 6], [1, 2], [7, 8, 9], [6, 7, 8, 9], [2, 5], [4, 5], [4, 5], [4, 5]]

private def witness10 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (5, 3), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (6, 3), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (4, 3), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 3), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 3), (6, 3), (4, 3), (5, 3), (0, 1), (2, 3), (3, 3), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 3), (0, 1), (1, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (3, 3), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 2)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1), (2, 2)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (1, 1), (2, 1), (2, 2), (2, 2), (0, 1)]]

private def scaled10 : Vector Nat 10 := #v[0, 0, 120, 48, 9, 129, 120, 12, 12, 12]

private def vertices10 : Vector code10.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code10.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code10.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code10.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code10.extra 5))⟩]

private def edges10 : List (code10.Vertex × code10.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code10.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code10.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code10.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code10.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code10.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code10.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code10.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code10.extra 5))⟩, Sum.inl 4)]

private def code11 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[0, 2, 0, 1, 1, 1].get⟩

private def adj11 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 5], [7, 8, 9], [2, 3], [2, 7, 8, 9], [4, 6], [4, 6], [4, 6]]

private def witness11 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (4, 3), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (6, 3), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (3, 3), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (5, 3), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 3), (6, 3), (3, 3), (5, 3), (0, 1), (4, 3), (2, 3), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (4, 3), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (2, 3), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 2), (2, 2)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (0, 1), (2, 2)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 2), (0, 1)]]

private def scaled11 : Vector Nat 10 := #v[0, 0, 138, 48, 9, 84, 129, 12, 12, 12]

private def vertices11 : Vector code11.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code11.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code11.extra 1))⟩, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code11.extra 5))⟩]

private def edges11 : List (code11.Vertex × code11.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code11.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code11.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code11.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code11.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code11.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code11.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code11.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code11.extra 5))⟩, Sum.inl 4)]

private def code12 : Code 5 6 := ⟨#v[0, 1, 2, 3, 3, 3].get, #v[2, 2, 4, 4, 4, 4].get, #v[1, 1, 0, 1, 1, 1].get⟩

private def adj12 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 4, 6], [2, 3], [7, 8, 9], [3, 7, 8, 9], [5, 6], [5, 6], [5, 6]]

private def witness12 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (5, 3), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 3), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 3), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 3), (4, 3), (5, 3), (3, 3), (4, 3), (0, 1), (2, 3), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 3), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 2)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 2), (2, 2), (0, 1)]]

private def scaled12 : Vector Nat 10 := #v[0, 48, 0, 144, 48, 9, 129, 12, 12, 12]

private def vertices12 : Vector code12.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code12.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code12.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code12.extra 5))⟩]

private def edges12 : List (code12.Vertex × code12.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code12.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code12.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code12.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code12.extra 1))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code12.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code12.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code12.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code12.extra 5))⟩, Sum.inl 4)]

private def code13 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[0, 0, 0, 0, 0, 5].get⟩

private def adj13 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 4], [2, 3, 5, 9], [4, 6], [5, 7], [6, 8], [7, 9], [4, 8]]

private def witness13 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (5, 2), (4, 2), (4, 2), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled13 : Vector Nat 10 := #v[0, 0, 16, 16, 44, 16, 8, 4, 8, 16]

private def vertices13 : Vector code13.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code13.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code13.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code13.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code13.extra 5))⟩, Sum.inr ⟨5, (⟨4, by decide⟩ : Fin (code13.extra 5))⟩]

private def edges13 : List (code13.Vertex × code13.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code13.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code13.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code13.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code13.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code13.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code13.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code13.extra 5))⟩), (Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code13.extra 5))⟩, Sum.inr ⟨5, (⟨4, by decide⟩ : Fin (code13.extra 5))⟩), (Sum.inr ⟨5, (⟨4, by decide⟩ : Fin (code13.extra 5))⟩, Sum.inl 4)]

private def code14 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[0, 0, 0, 0, 1, 4].get⟩

private def adj14 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 5], [2, 5, 6, 9], [3, 4], [4, 7], [6, 8], [7, 9], [4, 8]]

private def witness14 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(2, 1), (3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 2), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (5, 2), (3, 1), (4, 2), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (5, 2), (3, 1), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled14 : Vector Nat 10 := #v[0, 0, 26, 18, 44, 10, 12, 2, 2, 12]

private def vertices14 : Vector code14.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code14.extra 5))⟩]

private def edges14 : List (code14.Vertex × code14.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code14.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code14.extra 4))⟩, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code14.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code14.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code14.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code14.extra 5))⟩), (Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code14.extra 5))⟩, Sum.inl 4)]

private def code15 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[0, 0, 0, 0, 2, 3].get⟩

private def adj15 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 4], [1, 2, 5], [2, 6, 7, 9], [3, 6], [4, 5], [4, 8], [7, 9], [4, 8]]

private def witness15 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled15 : Vector Nat 10 := #v[0, 0, 32, 20, 41, 4, 8, 7, 1, 7]

private def vertices15 : Vector code15.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code15.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code15.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code15.extra 5))⟩]

private def edges15 : List (code15.Vertex × code15.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code15.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code15.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code15.extra 4))⟩, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code15.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code15.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code15.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code15.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code15.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code15.extra 5))⟩, Sum.inl 4)]

private def code16 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[0, 0, 0, 1, 1, 3].get⟩

private def adj16 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 3, 5], [1, 2, 6], [5, 6, 7, 9], [2, 4], [3, 4], [4, 8], [7, 9], [4, 8]]

private def witness16 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (5, 2), (4, 2), (4, 2), (2, 2), (3, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled16 : Vector Nat 10 := #v[0, 0, 20, 20, 39, 16, 16, 7, 1, 7]

private def vertices16 : Vector code16.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code16.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code16.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code16.extra 5))⟩]

private def edges16 : List (code16.Vertex × code16.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code16.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code16.extra 4))⟩, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code16.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code16.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code16.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code16.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code16.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code16.extra 5))⟩, Sum.inl 4)]

private def code17 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[0, 0, 1, 0, 0, 4].get⟩

private def adj17 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 5], [2, 3, 6, 9], [2, 3], [4, 7], [6, 8], [7, 9], [4, 8]]

private def witness17 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 2), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled17 : Vector Nat 10 := #v[0, 0, 21, 21, 46, 4, 12, 2, 2, 12]

private def vertices17 : Vector code17.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code17.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code17.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code17.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code17.extra 5))⟩]

private def edges17 : List (code17.Vertex × code17.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code17.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code17.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code17.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code17.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code17.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code17.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code17.extra 5))⟩), (Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code17.extra 5))⟩, Sum.inl 4)]

private def code18 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[0, 0, 1, 0, 1, 3].get⟩

private def adj18 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 5, 6], [2, 6, 7, 9], [2, 3], [3, 4], [4, 8], [7, 9], [4, 8]]

private def witness18 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled18 : Vector Nat 10 := #v[0, 0, 24, 18, 41, 8, 16, 7, 1, 7]

private def vertices18 : Vector code18.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code18.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code18.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code18.extra 5))⟩]

private def edges18 : List (code18.Vertex × code18.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code18.extra 4))⟩, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code18.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code18.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code18.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code18.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code18.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code18.extra 5))⟩, Sum.inl 4)]

private def code19 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[0, 0, 2, 0, 0, 3].get⟩

private def adj19 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4, 6], [2, 3, 7, 9], [2, 6], [3, 5], [4, 8], [7, 9], [4, 8]]

private def witness19 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (4, 2), (3, 2), (3, 2), (2, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled19 : Vector Nat 10 := #v[0, 0, 24, 24, 45, 4, 4, 7, 1, 7]

private def vertices19 : Vector code19.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code19.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code19.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code19.extra 5))⟩]

private def edges19 : List (code19.Vertex × code19.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code19.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code19.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code19.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code19.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code19.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code19.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code19.extra 5))⟩, Sum.inl 4)]

private def code20 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[0, 1, 0, 0, 0, 4].get⟩

private def adj20 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 5], [2, 4, 6, 9], [5, 7], [6, 8], [7, 9], [5, 8]]

private def witness20 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled20 : Vector Nat 10 := #v[0, 0, 8, 8, 14, 21, 6, 1, 1, 6]

private def vertices20 : Vector code20.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code20.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code20.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code20.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code20.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code20.extra 5))⟩]

private def edges20 : List (code20.Vertex × code20.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code20.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code20.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code20.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code20.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code20.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code20.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code20.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code20.extra 5))⟩, Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code20.extra 5))⟩), (Sum.inr ⟨5, (⟨3, by decide⟩ : Fin (code20.extra 5))⟩, Sum.inl 4)]

private def code21 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[0, 1, 0, 0, 1, 3].get⟩

private def adj21 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 5], [1, 4], [2, 3, 6], [2, 6, 7, 9], [4, 5], [5, 8], [7, 9], [5, 8]]

private def witness21 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (6, 4), (3, 2), (5, 4), (4, 4), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 2), (2, 1), (4, 2), (3, 2), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled21 : Vector Nat 10 := #v[0, 0, 56, 32, 60, 78, 24, 14, 2, 14]

private def vertices21 : Vector code21.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code21.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code21.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code21.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code21.extra 5))⟩]

private def edges21 : List (code21.Vertex × code21.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code21.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code21.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code21.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code21.extra 4))⟩, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code21.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code21.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code21.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code21.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code21.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code21.extra 5))⟩, Sum.inl 4)]

private def code22 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[0, 1, 0, 1, 0, 3].get⟩

private def adj22 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 4], [2, 3, 5], [4, 6, 7, 9], [2, 5], [5, 8], [7, 9], [5, 8]]

private def witness22 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 4), (5, 2), (4, 4), (4, 2), (3, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled22 : Vector Nat 10 := #v[0, 0, 38, 32, 72, 80, 16, 14, 2, 14]

private def vertices22 : Vector code22.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code22.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code22.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code22.extra 5))⟩]

private def edges22 : List (code22.Vertex × code22.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code22.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code22.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code22.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code22.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code22.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code22.extra 5))⟩, Sum.inl 4)]

private def code23 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[0, 1, 1, 0, 0, 3].get⟩

private def adj23 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 5, 6], [1, 4], [3, 5, 6], [2, 4, 7, 9], [2, 4], [5, 8], [7, 9], [5, 8]]

private def witness23 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (4, 2), (0, 1), (3, 2), (2, 2), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 2), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 2), (2, 1), (2, 2), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (3, 2), (4, 4), (3, 2)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (5, 2), (3, 2), (4, 2), (3, 2), (2, 2), (4, 4), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 2), (1, 1), (0, 1)]]

private def scaled23 : Vector Nat 10 := #v[0, 0, 40, 32, 64, 86, 12, 14, 2, 14]

private def vertices23 : Vector code23.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code23.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code23.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code23.extra 5))⟩]

private def edges23 : List (code23.Vertex × code23.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code23.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code23.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code23.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code23.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code23.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code23.extra 5))⟩, Sum.inl 4)]

private def code24 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[0, 2, 0, 0, 0, 3].get⟩

private def adj24 : Vector (List (Fin 10)) 10 := #v[[2], [3], [0, 4, 6], [1, 5], [2, 5, 6], [3, 4], [2, 4, 7, 9], [6, 8], [7, 9], [6, 8]]

private def witness24 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 2)], #v[(4, 2), (6, 2), (3, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled24 : Vector Nat 10 := #v[0, 0, 16, 16, 36, 28, 37, 7, 1, 7]

private def vertices24 : Vector code24.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code24.extra 1))⟩, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code24.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code24.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code24.extra 5))⟩]

private def edges24 : List (code24.Vertex × code24.Vertex) := [(Sum.inl 0, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code24.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code24.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code24.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code24.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code24.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code24.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code24.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code24.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code24.extra 5))⟩, Sum.inl 4)]

private def code25 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 4].get, #v[2, 3, 3, 4, 4, 4].get, #v[1, 1, 0, 0, 0, 3].get⟩

private def adj25 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 6], [2, 5], [3, 4, 6], [3, 5, 7, 9], [6, 8], [7, 9], [6, 8]]

private def witness25 : Vector (Vector (ℕ × ℕ) 10) 10 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (5, 2), (3, 2), (4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled25 : Vector Nat 10 := #v[0, 16, 0, 28, 16, 28, 37, 7, 1, 7]

private def vertices25 : Vector code25.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code25.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code25.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code25.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code25.extra 5))⟩]

private def edges25 : List (code25.Vertex × code25.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code25.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code25.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code25.extra 1))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code25.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code25.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code25.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code25.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code25.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code25.extra 5))⟩, Sum.inl 4)]

def keys : List (List ℕ) := [[32, 289, 577, 833, 833, 833],
  [32, 290, 576, 833, 833, 833],
  [33, 289, 576, 833, 833, 833],
  [32, 304, 560, 576, 832, 1093],
  [32, 304, 560, 576, 833, 1092],
  [32, 304, 560, 576, 834, 1091],
  [32, 304, 560, 577, 833, 1091],
  [32, 304, 561, 576, 832, 1092],
  [32, 304, 561, 576, 833, 1091],
  [32, 304, 562, 576, 832, 1091],
  [32, 305, 560, 576, 832, 1092],
  [32, 305, 560, 576, 833, 1091],
  [32, 305, 560, 577, 832, 1091],
  [32, 305, 561, 576, 832, 1091],
  [32, 306, 560, 576, 832, 1091],
  [33, 305, 560, 576, 832, 1091]]

macro "mostafaReplayOrbit5At10N16" : term =>
  `(show MostafaFinal.ScoresOn 5 keys from
      MostafaFourCore.scoresOn_cons_of_compact code10 adj10 witness10 scaled10 6 vertices10 edges10 [32, 289, 577, 833, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code11 adj11 witness11 scaled11 6 vertices11 edges11 [32, 290, 576, 833, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code12 adj12 witness12 scaled12 6 vertices12 edges12 [33, 289, 576, 833, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code13 adj13 witness13 scaled13 2 vertices13 edges13 [32, 304, 560, 576, 832, 1093]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code14 adj14 witness14 scaled14 2 vertices14 edges14 [32, 304, 560, 576, 833, 1092]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code15 adj15 witness15 scaled15 2 vertices15 edges15 [32, 304, 560, 576, 834, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code16 adj16 witness16 scaled16 2 vertices16 edges16 [32, 304, 560, 577, 833, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code17 adj17 witness17 scaled17 2 vertices17 edges17 [32, 304, 561, 576, 832, 1092]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code18 adj18 witness18 scaled18 2 vertices18 edges18 [32, 304, 561, 576, 833, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code19 adj19 witness19 scaled19 2 vertices19 edges19 [32, 304, 562, 576, 832, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code20 adj20 witness20 scaled20 1 vertices20 edges20 [32, 305, 560, 576, 832, 1092]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code21 adj21 witness21 scaled21 4 vertices21 edges21 [32, 305, 560, 576, 833, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code22 adj22 witness22 scaled22 4 vertices22 edges22 [32, 305, 560, 577, 832, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code23 adj23 witness23 scaled23 4 vertices23 edges23 [32, 305, 561, 576, 832, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code24 adj24 witness24 scaled24 2 vertices24 edges24 [32, 306, 560, 576, 832, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code25 adj25 witness25 scaled25 2 vertices25 edges25 [33, 305, 560, 576, 832, 1091]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 5))

end Orbit5At10N16
