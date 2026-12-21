/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFive/Orbit5At90N16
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
namespace Orbit5At90N16

private def code90 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 1, 1, 1, 1].get⟩

private def adj90 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 6, 7], [6, 8, 9], [2, 7, 8, 9], [3, 4], [3, 5], [4, 5], [4, 5]]

private def witness90 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (5, 2), (5, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 2), (1, 1), (4, 3), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 2)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 2), (1, 1), (3, 3), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (3, 3), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 3), (1, 1), (1, 1), (3, 3), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 3), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled90 : Vector Nat 10 := #v[0, 48, 0, 96, 41, 85, 38, 58, 12, 12]

private def vertices90 : Vector code90.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code90.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code90.extra 5))⟩]

private def edges90 : List (code90.Vertex × code90.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code90.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code90.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code90.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code90.extra 5))⟩, Sum.inl 4)]

private def code91 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 2, 0, 0, 2].get⟩

private def adj91 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 5, 6], [5, 7, 8], [2, 3, 4, 9], [3, 7], [4, 6], [4, 9], [5, 8]]

private def witness91 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (3, 2), (1, 1), (2, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (2, 2), (1, 1), (3, 1), (3, 2), (1, 1), (0, 1)]]

private def scaled91 : Vector Nat 10 := #v[0, 16, 0, 34, 15, 38, 6, 4, 2, 5]

private def vertices91 : Vector code91.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code91.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code91.extra 5))⟩]

private def edges91 : List (code91.Vertex × code91.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code91.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code91.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code91.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code91.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code91.extra 5))⟩, Sum.inl 4)]

private def code92 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 0, 2, 0, 1, 1].get⟩

private def adj92 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [5], [1, 5, 6], [7, 8, 9], [2, 3, 8, 9], [3, 7], [4, 6], [4, 5], [4, 5]]

private def witness92 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 3), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 3), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 3), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(5, 3), (4, 3), (3, 2), (3, 3), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 3), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(4, 1), (3, 1), (4, 3), (2, 1), (1, 1), (3, 3), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (2, 2), (0, 1)]]

private def scaled92 : Vector Nat 10 := #v[0, 48, 0, 106, 29, 105, 28, 18, 16, 16]

private def vertices92 : Vector code92.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code92.extra 5))⟩]

private def edges92 : List (code92.Vertex × code92.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code92.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code92.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code92.extra 5))⟩, Sum.inl 4)]

private def code93 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 1, 0, 0, 0, 3].get⟩

private def adj93 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 6], [2, 6], [3, 6, 7], [3, 4, 5, 9], [5, 8], [7, 9], [6, 8]]

private def witness93 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (4, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled93 : Vector Nat 10 := #v[0, 16, 0, 28, 16, 15, 39, 5, 2, 9]

private def vertices93 : Vector code93.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code93.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code93.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code93.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code93.extra 5))⟩]

private def edges93 : List (code93.Vertex × code93.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code93.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code93.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code93.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code93.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code93.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code93.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code93.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code93.extra 5))⟩, Sum.inl 4)]

private def code94 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 1, 0, 0, 1, 2].get⟩

private def adj94 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 6], [2, 6], [3, 7, 8], [3, 4, 7, 9], [5, 6], [5, 9], [6, 8]]

private def witness94 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled94 : Vector Nat 10 := #v[0, 16, 0, 31, 16, 11, 39, 3, 2, 6]

private def vertices94 : Vector code94.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code94.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code94.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code94.extra 5))⟩]

private def edges94 : List (code94.Vertex × code94.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code94.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code94.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code94.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code94.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code94.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code94.extra 5))⟩, Sum.inl 4)]

private def code95 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 1, 0, 1, 0, 2].get⟩

private def adj95 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 7], [2, 6], [3, 6, 8], [4, 5, 7, 9], [3, 6], [5, 9], [6, 8]]

private def witness95 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (5, 2), (3, 1), (4, 2), (3, 1), (4, 1), (5, 3)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (4, 2), (2, 1), (3, 2), (2, 1), (3, 1), (4, 3)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (3, 2), (1, 1), (2, 2), (1, 1), (2, 1), (3, 3)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 2), (1, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 2), (1, 1), (2, 2), (3, 3), (0, 1), (1, 1)], #v[(5, 3), (4, 3), (3, 1), (3, 3), (2, 1), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled95 : Vector Nat 10 := #v[0, 48, 0, 89, 48, 70, 112, 33, 9, 11]

private def vertices95 : Vector code95.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code95.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code95.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code95.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code95.extra 5))⟩]

private def edges95 : List (code95.Vertex × code95.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code95.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code95.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code95.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code95.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code95.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code95.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code95.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code95.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code95.extra 5))⟩, Sum.inl 4)]

private def code96 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 1, 0, 1, 1, 1].get⟩

private def adj96 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 7], [2, 6], [3, 8, 9], [4, 7, 8, 9], [3, 6], [5, 6], [5, 6]]

private def witness96 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (3, 2), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled96 : Vector Nat 10 := #v[0, 16, 0, 30, 16, 13, 33, 18, 3, 3]

private def vertices96 : Vector code96.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code96.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code96.extra 5))⟩]

private def edges96 : List (code96.Vertex × code96.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code96.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code96.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code96.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code96.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code96.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code96.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code96.extra 5))⟩, Sum.inl 4)]

private def code97 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 1, 1, 0, 0, 2].get⟩

private def adj97 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 7], [2, 6], [6, 7, 8], [3, 4, 5, 9], [3, 5], [5, 9], [6, 8]]

private def witness97 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (3, 1), (5, 3), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (4, 3), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 3), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 2), (3, 2), (2, 1)], #v[(4, 2), (3, 2), (3, 1), (2, 2), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (4, 2), (1, 1), (3, 2), (1, 1), (2, 2), (0, 1), (2, 1), (3, 3)], #v[(5, 3), (4, 3), (4, 2), (3, 3), (3, 2), (1, 1), (2, 2), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 2), (1, 1), (3, 3), (1, 1), (0, 1)]]

private def scaled97 : Vector Nat 10 := #v[0, 48, 0, 95, 48, 40, 130, 15, 5, 15]

private def vertices97 : Vector code97.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code97.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code97.extra 5))⟩]

private def edges97 : List (code97.Vertex × code97.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code97.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code97.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code97.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code97.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code97.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code97.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code97.extra 5))⟩, Sum.inl 4)]

private def code98 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 1, 1, 0, 1, 1].get⟩

private def adj98 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 6, 7], [2, 6], [7, 8, 9], [3, 4, 8, 9], [3, 5], [5, 6], [5, 6]]

private def witness98 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 2), (0, 1), (2, 2), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled98 : Vector Nat 10 := #v[0, 16, 0, 34, 16, 5, 41, 6, 3, 3]

private def vertices98 : Vector code98.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code98.extra 5))⟩]

private def edges98 : List (code98.Vertex × code98.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code98.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code98.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code98.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code98.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code98.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code98.extra 5))⟩, Sum.inl 4)]

private def code99 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 2, 0, 0, 0, 2].get⟩

private def adj99 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 7], [2, 6], [3, 7, 8], [4, 7], [3, 5, 6, 9], [5, 9], [7, 8]]

private def witness99 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (5, 2), (2, 1), (4, 2), (1, 1), (3, 2), (2, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 2), (2, 1), (1, 1), (1, 1), (0, 1)]]

private def scaled99 : Vector Nat 10 := #v[0, 16, 0, 28, 16, 10, 28, 43, 1, 4]

private def vertices99 : Vector code99.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code99.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code99.extra 1))⟩, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code99.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code99.extra 5))⟩]

private def edges99 : List (code99.Vertex × code99.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code99.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code99.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code99.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code99.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code99.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code99.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code99.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code99.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code99.extra 5))⟩, Sum.inl 4)]

private def code100 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[1, 2, 0, 0, 1, 1].get⟩

private def adj100 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4], [1, 5, 7], [2, 6], [3, 8, 9], [4, 7], [3, 6, 8, 9], [5, 7], [5, 7]]

private def witness100 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (4, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (3, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 3), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 3), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (5, 3), (1, 1), (4, 3), (0, 1), (3, 3), (2, 3), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 3), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 3), (1, 1), (0, 1), (1, 1), (1, 1)], #v[(4, 2), (3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 2)], #v[(4, 2), (3, 2), (4, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1)]]

private def scaled100 : Vector Nat 10 := #v[0, 48, 0, 92, 48, 21, 84, 129, 8, 8]

private def vertices100 : Vector code100.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code100.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code100.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code100.extra 1))⟩, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code100.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code100.extra 5))⟩]

private def edges100 : List (code100.Vertex × code100.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code100.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code100.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code100.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code100.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code100.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code100.extra 1))⟩, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code100.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code100.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code100.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code100.extra 5))⟩, Sum.inl 4)]

private def code101 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 0, 0, 0, 0, 3].get⟩

private def adj101 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 4], [3, 5, 6], [4, 6, 7], [2, 4, 5, 9], [5, 8], [7, 9], [6, 8]]

private def witness101 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled101 : Vector Nat 10 := #v[0, 16, 0, 28, 36, 16, 30, 6, 2, 8]

private def vertices101 : Vector code101.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code101.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code101.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code101.extra 5))⟩]

private def edges101 : List (code101.Vertex × code101.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code101.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code101.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code101.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code101.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code101.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code101.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code101.extra 5))⟩, Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code101.extra 5))⟩), (Sum.inr ⟨5, (⟨2, by decide⟩ : Fin (code101.extra 5))⟩, Sum.inl 4)]

private def code102 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 0, 0, 0, 1, 2].get⟩

private def adj102 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 4], [3, 5, 6], [4, 7, 8], [2, 4, 7, 9], [5, 6], [5, 9], [6, 8]]

private def witness102 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled102 : Vector Nat 10 := #v[0, 16, 0, 28, 38, 14, 30, 2, 2, 4]

private def vertices102 : Vector code102.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code102.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code102.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code102.extra 5))⟩]

private def edges102 : List (code102.Vertex × code102.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code102.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code102.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code102.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code102.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code102.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code102.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code102.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code102.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code102.extra 5))⟩, Sum.inl 4)]

private def code103 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 0, 0, 1, 0, 2].get⟩

private def adj103 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 4], [3, 5, 7], [4, 6, 8], [2, 5, 7, 9], [4, 6], [5, 9], [6, 8]]

private def witness103 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (0, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 3)], #v[(6, 2), (5, 2), (0, 1), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 3)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 2)], #v[(5, 2), (4, 2), (1, 1), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 3), (2, 1)], #v[(5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (1, 1), (2, 2), (3, 3), (0, 1), (1, 1)], #v[(6, 3), (5, 3), (2, 1), (4, 3), (3, 3), (2, 2), (1, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled103 : Vector Nat 10 := #v[0, 48, 0, 84, 113, 74, 80, 32, 11, 8]

private def vertices103 : Vector code103.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code103.extra 3))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code103.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code103.extra 5))⟩]

private def edges103 : List (code103.Vertex × code103.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code103.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code103.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code103.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code103.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code103.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code103.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code103.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code103.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code103.extra 5))⟩, Sum.inl 4)]

private def code104 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 0, 0, 1, 1, 1].get⟩

private def adj104 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 4], [3, 5, 7], [4, 8, 9], [2, 7, 8, 9], [4, 6], [5, 6], [5, 6]]

private def witness104 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (3, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled104 : Vector Nat 10 := #v[0, 16, 0, 28, 38, 17, 21, 16, 2, 2]

private def vertices104 : Vector code104.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code104.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code104.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code104.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code104.extra 5))⟩]

private def edges104 : List (code104.Vertex × code104.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code104.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code104.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code104.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code104.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code104.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code104.extra 3))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code104.extra 4))⟩, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code104.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code104.extra 5))⟩, Sum.inl 4)]

private def code105 : Code 5 6 := ⟨#v[0, 1, 2, 2, 3, 3].get, #v[2, 4, 3, 4, 4, 4].get, #v[2, 0, 1, 0, 0, 2].get⟩

private def adj105 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [6], [1, 4], [3, 6, 7], [6, 7, 8], [2, 4, 5, 9], [4, 5], [5, 9], [6, 8]]

private def witness105 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (3, 1), (5, 2), (4, 1), (4, 1), (6, 3), (5, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (4, 2), (3, 1), (3, 1), (5, 3), (4, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 3), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (3, 3), (2, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 2), (2, 2), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 2), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 2), (0, 1), (2, 1), (3, 3)], #v[(6, 3), (5, 3), (3, 2), (4, 3), (3, 3), (1, 1), (2, 2), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 2), (1, 1), (3, 3), (1, 1), (0, 1)]]

private def scaled105 : Vector Nat 10 := #v[0, 48, 0, 84, 116, 38, 107, 20, 5, 14]

private def vertices105 : Vector code105.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code105.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code105.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code105.extra 2))⟩, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code105.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code105.extra 5))⟩]

private def edges105 : List (code105.Vertex × code105.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code105.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code105.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code105.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code105.extra 0))⟩, Sum.inl 2), (Sum.inl 1, Sum.inl 4), (Sum.inl 2, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code105.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code105.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 4), (Sum.inl 3, Sum.inl 4), (Sum.inl 3, Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code105.extra 5))⟩), (Sum.inr ⟨5, (⟨0, by decide⟩ : Fin (code105.extra 5))⟩, Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code105.extra 5))⟩), (Sum.inr ⟨5, (⟨1, by decide⟩ : Fin (code105.extra 5))⟩, Sum.inl 4)]

def keys : List (List ℕ) := [[33, 320, 561, 577, 833, 833],
  [33, 320, 562, 576, 832, 834],
  [33, 320, 562, 576, 833, 833],
  [33, 321, 560, 576, 832, 835],
  [33, 321, 560, 576, 833, 834],
  [33, 321, 560, 577, 832, 834],
  [33, 321, 560, 577, 833, 833],
  [33, 321, 561, 576, 832, 834],
  [33, 321, 561, 576, 833, 833],
  [33, 322, 560, 576, 832, 834],
  [33, 322, 560, 576, 833, 833],
  [34, 320, 560, 576, 832, 835],
  [34, 320, 560, 576, 833, 834],
  [34, 320, 560, 577, 832, 834],
  [34, 320, 560, 577, 833, 833],
  [34, 320, 561, 576, 832, 834]]

macro "mostafaReplayOrbit5At90N16" : term =>
  `(show MostafaFinal.ScoresOn 5 keys from
      MostafaFourCore.scoresOn_cons_of_compact code90 adj90 witness90 scaled90 6 vertices90 edges90 [33, 320, 561, 577, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code91 adj91 witness91 scaled91 2 vertices91 edges91 [33, 320, 562, 576, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code92 adj92 witness92 scaled92 6 vertices92 edges92 [33, 320, 562, 576, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code93 adj93 witness93 scaled93 2 vertices93 edges93 [33, 321, 560, 576, 832, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code94 adj94 witness94 scaled94 2 vertices94 edges94 [33, 321, 560, 576, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code95 adj95 witness95 scaled95 6 vertices95 edges95 [33, 321, 560, 577, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code96 adj96 witness96 scaled96 2 vertices96 edges96 [33, 321, 560, 577, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code97 adj97 witness97 scaled97 6 vertices97 edges97 [33, 321, 561, 576, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code98 adj98 witness98 scaled98 2 vertices98 edges98 [33, 321, 561, 576, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code99 adj99 witness99 scaled99 2 vertices99 edges99 [33, 322, 560, 576, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code100 adj100 witness100 scaled100 6 vertices100 edges100 [33, 322, 560, 576, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code101 adj101 witness101 scaled101 2 vertices101 edges101 [34, 320, 560, 576, 832, 835]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code102 adj102 witness102 scaled102 2 vertices102 edges102 [34, 320, 560, 576, 833, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code103 adj103 witness103 scaled103 6 vertices103 edges103 [34, 320, 560, 577, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code104 adj104 witness104 scaled104 2 vertices104 edges104 [34, 320, 560, 577, 833, 833]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code105 adj105 witness105 scaled105 6 vertices105 edges105 [34, 320, 561, 576, 832, 834]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 5))

end Orbit5At90N16
