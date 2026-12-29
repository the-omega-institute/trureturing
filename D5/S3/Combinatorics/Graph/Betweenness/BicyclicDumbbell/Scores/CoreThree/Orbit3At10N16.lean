/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreThree/Orbit3At10N16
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
namespace Orbit3At10N16

private def code10 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[0, 2, 3, 2].get⟩

private def adj10 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3, 5], [4, 7, 8, 9], [1, 4], [2, 3], [1, 6], [5, 7], [2, 6], [2, 9], [2, 8]]

private def witness10 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled10 : Vector Nat 10 := #v[0, 11, 17, 9, 10, 5, 6, 7, 0, 0]

private def vertices10 : Vector code10.Vertex 10 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code10.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code10.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code10.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code10.extra 3))⟩]

private def edges10 : List (code10.Vertex × code10.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code10.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code10.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code10.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code10.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code10.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code10.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code10.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code10.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code10.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code10.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code10.extra 3))⟩, Sum.inl 2)]

private def code11 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 1, 5].get⟩

private def adj11 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5, 9], [2, 3], [3, 6], [5, 7], [6, 8], [7, 9], [3, 8]]

private def witness11 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled11 : Vector Nat 10 := #v[0, 16, 28, 44, 0, 16, 8, 4, 8, 16]

private def vertices11 : Vector code11.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code11.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code11.extra 3))⟩]

private def edges11 : List (code11.Vertex × code11.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code11.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code11.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code11.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code11.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code11.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code11.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code11.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code11.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code11.extra 3))⟩, Sum.inl 2)]

private def code12 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 2, 4].get⟩

private def adj12 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6, 9], [2, 5], [3, 4], [3, 7], [6, 8], [7, 9], [3, 8]]

private def witness12 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled12 : Vector Nat 10 := #v[0, 16, 33, 45, 3, 5, 12, 2, 2, 12]

private def vertices12 : Vector code12.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code12.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code12.extra 3))⟩]

private def edges12 : List (code12.Vertex × code12.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code12.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code12.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code12.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code12.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code12.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code12.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code12.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code12.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code12.extra 3))⟩, Sum.inl 2)]

private def code13 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 3, 3].get⟩

private def adj13 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 6, 7, 9], [2, 5], [4, 6], [3, 5], [3, 8], [7, 9], [3, 8]]

private def witness13 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled13 : Vector Nat 10 := #v[0, 16, 36, 43, 6, 2, 8, 7, 1, 7]

private def vertices13 : Vector code13.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code13.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code13.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code13.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code13.extra 3))⟩]

private def edges13 : List (code13.Vertex × code13.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code13.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code13.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code13.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code13.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code13.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code13.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code13.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code13.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code13.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code13.extra 3))⟩, Sum.inl 2)]

private def code14 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 0, 4, 2].get⟩

private def adj14 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 3, 4], [2, 7, 8, 9], [2, 5], [4, 6], [5, 7], [3, 6], [3, 9], [3, 8]]

private def witness14 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled14 : Vector Nat 10 := #v[0, 16, 38, 38, 12, 6, 6, 12, 0, 0]

private def vertices14 : Vector code14.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code14.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code14.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code14.extra 3))⟩]

private def edges14 : List (code14.Vertex × code14.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code14.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code14.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code14.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code14.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code14.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code14.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code14.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code14.extra 3))⟩, Sum.inl 2)]

private def code15 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 1, 4].get⟩

private def adj15 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 5], [4, 5, 6, 9], [2, 3], [2, 3], [3, 7], [6, 8], [7, 9], [3, 8]]

private def witness15 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 2), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled15 : Vector Nat 10 := #v[0, 16, 29, 43, 15, 15, 12, 2, 2, 12]

private def vertices15 : Vector code15.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code15.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code15.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code15.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code15.extra 3))⟩]

private def edges15 : List (code15.Vertex × code15.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code15.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code15.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code15.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code15.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code15.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code15.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code15.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code15.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code15.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code15.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code15.extra 3))⟩, Sum.inl 2)]

private def code16 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 2, 3].get⟩

private def adj16 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 5], [4, 6, 7, 9], [2, 3], [2, 6], [3, 5], [3, 8], [7, 9], [3, 8]]

private def witness16 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled16 : Vector Nat 10 := #v[0, 16, 30, 39, 24, 6, 8, 7, 1, 7]

private def vertices16 : Vector code16.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code16.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code16.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code16.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code16.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code16.extra 3))⟩]

private def edges16 : List (code16.Vertex × code16.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code16.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code16.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code16.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code16.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code16.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code16.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code16.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code16.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code16.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code16.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code16.extra 3))⟩, Sum.inl 2)]

private def code17 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 1, 3, 2].get⟩

private def adj17 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 5], [4, 7, 8, 9], [2, 3], [2, 6], [5, 7], [3, 6], [3, 9], [3, 8]]

private def witness17 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled17 : Vector Nat 10 := #v[0, 16, 34, 34, 24, 10, 8, 10, 0, 0]

private def vertices17 : Vector code17.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code17.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code17.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code17.extra 3))⟩]

private def edges17 : List (code17.Vertex × code17.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code17.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code17.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code17.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code17.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code17.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code17.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code17.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code17.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code17.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code17.extra 3))⟩, Sum.inl 2)]

private def code18 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[1, 2, 2, 2].get⟩

private def adj18 : Vector (List (Fin 10)) 10 := #v[[1], [0, 2], [1, 4, 6], [5, 7, 8, 9], [2, 5], [3, 4], [2, 7], [3, 6], [3, 9], [3, 8]]

private def witness18 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled18 : Vector Nat 10 := #v[0, 16, 32, 32, 16, 16, 16, 16, 0, 0]

private def vertices18 : Vector code18.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code18.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code18.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code18.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code18.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code18.extra 3))⟩]

private def edges18 : List (code18.Vertex × code18.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code18.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code18.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code18.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code18.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code18.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code18.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code18.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code18.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code18.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code18.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code18.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code18.extra 3))⟩, Sum.inl 2)]

private def code19 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 1, 4].get⟩

private def adj19 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6, 9], [2, 4], [4, 7], [6, 8], [7, 9], [4, 8]]

private def witness19 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled19 : Vector Nat 10 := #v[0, 8, 18, 14, 21, 0, 6, 1, 1, 6]

private def vertices19 : Vector code19.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code19.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code19.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code19.extra 3))⟩]

private def edges19 : List (code19.Vertex × code19.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code19.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code19.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code19.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code19.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code19.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code19.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code19.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code19.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code19.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code19.extra 3))⟩, Sum.inl 2)]

private def code20 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 2, 3].get⟩

private def adj20 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7, 9], [2, 6], [4, 5], [4, 8], [7, 9], [4, 8]]

private def witness20 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 4), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled20 : Vector Nat 10 := #v[0, 32, 80, 56, 82, 8, 8, 14, 2, 14]

private def vertices20 : Vector code20.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code20.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code20.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code20.extra 3))⟩]

private def edges20 : List (code20.Vertex × code20.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code20.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code20.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code20.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code20.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code20.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code20.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code20.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code20.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code20.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code20.extra 3))⟩, Sum.inl 2)]

private def code21 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 0, 3, 2].get⟩

private def adj21 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 7, 8, 9], [2, 6], [5, 7], [4, 6], [4, 9], [4, 8]]

private def witness21 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled21 : Vector Nat 10 := #v[0, 8, 21, 14, 18, 4, 1, 3, 0, 0]

private def vertices21 : Vector code21.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code21.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code21.extra 0))⟩, Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code21.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code21.extra 3))⟩]

private def edges21 : List (code21.Vertex × code21.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code21.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code21.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code21.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code21.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code21.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code21.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code21.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code21.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code21.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code21.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code21.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code21.extra 3))⟩, Sum.inl 2)]

private def code22 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 1, 3].get⟩

private def adj22 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 6, 7, 9], [2, 4], [2, 4], [4, 8], [7, 9], [4, 8]]

private def witness22 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (4, 1), (6, 2), (7, 4), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (3, 1), (3, 1), (5, 2), (6, 4), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (1, 1), (3, 2), (4, 4), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 2), (5, 4), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 4), (6, 4), (4, 4), (5, 4), (2, 2), (3, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled22 : Vector Nat 10 := #v[0, 32, 74, 56, 76, 32, 32, 14, 2, 14]

private def vertices22 : Vector code22.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code22.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code22.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code22.extra 3))⟩]

private def edges22 : List (code22.Vertex × code22.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code22.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code22.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code22.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code22.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code22.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code22.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code22.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code22.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code22.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code22.extra 3))⟩, Sum.inl 2)]

private def code23 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[2, 1, 2, 2].get⟩

private def adj23 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [3, 5, 6], [1, 2], [5, 7, 8, 9], [2, 4], [2, 7], [4, 6], [4, 9], [4, 8]]

private def witness23 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled23 : Vector Nat 10 := #v[0, 8, 19, 14, 15, 12, 4, 3, 0, 0]

private def vertices23 : Vector code23.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code23.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code23.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code23.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code23.extra 3))⟩]

private def edges23 : List (code23.Vertex × code23.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code23.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code23.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code23.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code23.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code23.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code23.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code23.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code23.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code23.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code23.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code23.extra 3))⟩, Sum.inl 2)]

private def code24 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 0, 1, 3].get⟩

private def adj24 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 5], [2, 6, 7, 9], [2, 3], [2, 4], [4, 8], [7, 9], [4, 8]]

private def witness24 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled24 : Vector Nat 10 := #v[0, 16, 40, 28, 37, 36, 0, 7, 1, 7]

private def vertices24 : Vector code24.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code24.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code24.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code24.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code24.extra 3))⟩]

private def edges24 : List (code24.Vertex × code24.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code24.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code24.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code24.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code24.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code24.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code24.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code24.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code24.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code24.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code24.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code24.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code24.extra 3))⟩, Sum.inl 2)]

private def code25 : Code 3 4 := ⟨#v[0, 1, 1, 2].get, #v[1, 2, 2, 2].get, #v[3, 0, 2, 2].get⟩

private def adj25 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 6], [1, 5], [2, 7, 8, 9], [2, 3], [2, 7], [4, 6], [4, 9], [4, 8]]

private def witness25 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 2), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 1), (5, 2), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled25 : Vector Nat 10 := #v[0, 16, 43, 28, 33, 36, 5, 3, 0, 0]

private def vertices25 : Vector code25.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inl 2, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code25.extra 3))⟩]

private def edges25 : List (code25.Vertex × code25.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code25.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code25.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code25.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code25.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code25.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code25.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code25.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code25.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code25.extra 3))⟩, Sum.inl 2)]

def keys : List (List ℕ) := [[16, 290, 291, 546],
  [17, 288, 289, 549],
  [17, 288, 290, 548],
  [17, 288, 291, 547],
  [17, 288, 292, 546],
  [17, 289, 289, 548],
  [17, 289, 290, 547],
  [17, 289, 291, 546],
  [17, 290, 290, 546],
  [18, 288, 289, 548],
  [18, 288, 290, 547],
  [18, 288, 291, 546],
  [18, 289, 289, 547],
  [18, 289, 290, 546],
  [19, 288, 289, 547],
  [19, 288, 290, 546]]

macro "mostafaReplayOrbit3At10N16" : term =>
  `(show MostafaFinal.ScoresOn 3 keys from
      MostafaFourCore.scoresOn_cons_of_compact code10 adj10 witness10 scaled10 1 vertices10 edges10 [16, 290, 291, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code11 adj11 witness11 scaled11 2 vertices11 edges11 [17, 288, 289, 549]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code12 adj12 witness12 scaled12 2 vertices12 edges12 [17, 288, 290, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code13 adj13 witness13 scaled13 2 vertices13 edges13 [17, 288, 291, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code14 adj14 witness14 scaled14 2 vertices14 edges14 [17, 288, 292, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code15 adj15 witness15 scaled15 2 vertices15 edges15 [17, 289, 289, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code16 adj16 witness16 scaled16 2 vertices16 edges16 [17, 289, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code17 adj17 witness17 scaled17 2 vertices17 edges17 [17, 289, 291, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code18 adj18 witness18 scaled18 2 vertices18 edges18 [17, 290, 290, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code19 adj19 witness19 scaled19 1 vertices19 edges19 [18, 288, 289, 548]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code20 adj20 witness20 scaled20 4 vertices20 edges20 [18, 288, 290, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code21 adj21 witness21 scaled21 1 vertices21 edges21 [18, 288, 291, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code22 adj22 witness22 scaled22 4 vertices22 edges22 [18, 289, 289, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code23 adj23 witness23 scaled23 1 vertices23 edges23 [18, 289, 290, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code24 adj24 witness24 scaled24 2 vertices24 edges24 [19, 288, 289, 547]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code25 adj25 witness25 scaled25 2 vertices25 edges25 [19, 288, 290, 546]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 3))

end Orbit3At10N16
