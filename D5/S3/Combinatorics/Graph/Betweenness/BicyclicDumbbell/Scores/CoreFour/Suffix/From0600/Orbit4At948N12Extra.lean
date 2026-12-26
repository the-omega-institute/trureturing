/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At948N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 948 through 959. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At948N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code948 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 1, 4].get⟩

private def adj948 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 8], [2, 7, 11], [2, 3], [4, 5], [4, 9], [8, 10], [9, 11], [5, 10]]

private def witness948 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled948 : Vector Nat 12 := #v[0, 20, 59, 36, 31, 31, 48, 3, 16, 6, 6, 16]

private def vertices948 : Vector code948.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code948.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code948.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code948.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code948.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code948.extra 4))⟩]

private def edges948 : List (code948.Vertex × code948.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code948.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code948.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code948.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code948.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code948.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code948.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code948.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code948.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code948.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code948.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code948.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code948.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code948.extra 4))⟩, Sum.inl 3)]

private def code949 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 2, 3].get⟩

private def adj949 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 9], [2, 8, 11], [2, 3], [4, 8], [5, 7], [4, 10], [9, 11], [5, 10]]

private def witness949 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled949 : Vector Nat 12 := #v[0, 20, 60, 36, 32, 32, 48, 4, 4, 10, 4, 10]

private def vertices949 : Vector code949.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code949.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code949.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code949.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code949.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code949.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code949.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code949.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code949.extra 4))⟩]

private def edges949 : List (code949.Vertex × code949.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code949.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code949.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code949.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code949.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code949.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code949.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code949.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code949.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code949.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code949.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code949.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code949.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code949.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code949.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code949.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code949.extra 4))⟩, Sum.inl 3)]

private def code950 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 0, 4].get⟩

private def adj950 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 7, 11], [2, 3], [2, 5], [4, 9], [8, 10], [9, 11], [5, 10]]

private def witness950 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (0, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 2), (4, 1), (4, 3), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 3), (7, 3), (4, 3), (6, 3), (3, 2), (2, 1), (5, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled950 : Vector Nat 12 := #v[0, 60, 176, 108, 132, 84, 144, 40, 56, 22, 14, 40]

private def vertices950 : Vector code950.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code950.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code950.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code950.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code950.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code950.extra 4))⟩]

private def edges950 : List (code950.Vertex × code950.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code950.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code950.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code950.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code950.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code950.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code950.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code950.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code950.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code950.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code950.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code950.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code950.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code950.extra 4))⟩, Sum.inl 3)]

private def code951 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 1, 3].get⟩

private def adj951 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [7, 8, 11], [2, 3], [2, 5], [4, 5], [4, 10], [9, 11], [5, 10]]

private def witness951 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled951 : Vector Nat 12 := #v[0, 20, 60, 36, 36, 20, 48, 20, 4, 14, 4, 6]

private def vertices951 : Vector code951.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code951.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code951.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code951.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code951.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code951.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code951.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code951.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code951.extra 4))⟩]

private def edges951 : List (code951.Vertex × code951.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code951.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code951.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code951.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code951.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code951.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code951.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code951.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code951.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code951.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code951.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code951.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code951.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code951.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code951.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code951.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code951.extra 4))⟩, Sum.inl 3)]

private def code952 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 2, 2].get⟩

private def adj952 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 10], [7, 9, 11], [2, 3], [2, 5], [4, 9], [5, 8], [4, 11], [5, 10]]

private def witness952 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 3), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 3), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled952 : Vector Nat 12 := #v[0, 60, 182, 108, 108, 60, 144, 62, 26, 14, 26, 14]

private def vertices952 : Vector code952.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code952.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code952.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code952.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code952.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code952.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code952.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code952.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code952.extra 4))⟩]

private def edges952 : List (code952.Vertex × code952.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code952.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code952.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code952.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code952.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code952.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code952.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code952.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code952.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code952.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code952.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code952.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code952.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code952.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code952.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code952.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code952.extra 4))⟩, Sum.inl 3)]

private def code953 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 0, 3].get⟩

private def adj953 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 8, 11], [2, 3], [2, 8], [5, 7], [4, 10], [9, 11], [5, 10]]

private def witness953 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled953 : Vector Nat 12 := #v[0, 20, 61, 36, 47, 23, 48, 10, 5, 13, 2, 5]

private def vertices953 : Vector code953.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code953.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code953.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code953.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code953.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code953.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code953.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code953.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code953.extra 4))⟩]

private def edges953 : List (code953.Vertex × code953.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code953.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code953.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code953.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code953.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code953.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code953.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code953.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code953.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code953.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code953.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code953.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code953.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code953.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code953.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code953.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code953.extra 4))⟩, Sum.inl 3)]

private def code954 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 1, 2].get⟩

private def adj954 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 10], [8, 9, 11], [2, 3], [2, 8], [5, 7], [4, 5], [4, 11], [5, 10]]

private def witness954 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled954 : Vector Nat 12 := #v[0, 20, 62, 36, 40, 12, 48, 16, 10, 8, 12, 4]

private def vertices954 : Vector code954.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code954.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code954.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code954.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code954.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code954.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code954.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code954.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code954.extra 4))⟩]

private def edges954 : List (code954.Vertex × code954.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code954.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code954.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code954.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code954.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code954.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code954.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code954.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code954.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code954.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code954.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code954.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code954.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code954.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code954.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code954.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code954.extra 4))⟩, Sum.inl 3)]

private def code955 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 0, 2].get⟩

private def adj955 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 10], [4, 9, 11], [2, 3], [2, 8], [7, 9], [5, 8], [4, 11], [5, 10]]

private def witness955 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 2), (3, 1), (3, 1), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (1, 1), (4, 2), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled955 : Vector Nat 12 := #v[0, 60, 192, 108, 128, 68, 144, 50, 26, 24, 20, 8]

private def vertices955 : Vector code955.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code955.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code955.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code955.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code955.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code955.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code955.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code955.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code955.extra 4))⟩]

private def edges955 : List (code955.Vertex × code955.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code955.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code955.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code955.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code955.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code955.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code955.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code955.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code955.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code955.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code955.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code955.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code955.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code955.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code955.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code955.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code955.extra 4))⟩, Sum.inl 3)]

private def code956 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 1, 1].get⟩

private def adj956 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 10, 11], [9, 10, 11], [2, 3], [2, 8], [7, 9], [5, 8], [4, 5], [4, 5]]

private def witness956 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (7, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled956 : Vector Nat 12 := #v[0, 20, 64, 36, 35, 11, 48, 22, 14, 8, 7, 7]

private def vertices956 : Vector code956.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code956.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code956.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code956.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code956.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code956.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code956.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code956.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code956.extra 4))⟩]

private def edges956 : List (code956.Vertex × code956.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code956.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code956.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code956.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code956.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code956.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code956.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code956.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code956.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code956.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code956.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code956.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code956.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code956.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code956.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code956.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code956.extra 4))⟩, Sum.inl 3)]

private def code957 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 4, 0, 1].get⟩

private def adj957 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 11], [4, 10, 11], [2, 3], [2, 8], [7, 9], [8, 10], [5, 9], [4, 5]]

private def witness957 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled957 : Vector Nat 12 := #v[0, 20, 65, 36, 35, 19, 48, 23, 14, 7, 9, 0]

private def vertices957 : Vector code957.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code957.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code957.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code957.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code957.extra 4))⟩]

private def edges957 : List (code957.Vertex × code957.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code957.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code957.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code957.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code957.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code957.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code957.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code957.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code957.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code957.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code957.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code957.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code957.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code957.extra 4))⟩, Sum.inl 3)]

private def code958 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 0, 3].get⟩

private def adj958 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 8, 11], [2, 3], [2, 6], [4, 10], [9, 11], [6, 10]]

private def witness958 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (2, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled958 : Vector Nat 12 := #v[0, 20, 58, 36, 27, 25, 27, 48, 25, 9, 2, 9]

private def vertices958 : Vector code958.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code958.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code958.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code958.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code958.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code958.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code958.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code958.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code958.extra 4))⟩]

private def edges958 : List (code958.Vertex × code958.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code958.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code958.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code958.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code958.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code958.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code958.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code958.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code958.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code958.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code958.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code958.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code958.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code958.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code958.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code958.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code958.extra 4))⟩, Sum.inl 3)]

private def code959 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 1, 2].get⟩

private def adj959 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 10], [2, 4], [8, 9, 11], [2, 3], [2, 6], [4, 6], [4, 11], [6, 10]]

private def witness959 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 2), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 2), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled959 : Vector Nat 12 := #v[0, 20, 60, 36, 24, 26, 24, 48, 26, 4, 4, 4]

private def vertices959 : Vector code959.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code959.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code959.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code959.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code959.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code959.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code959.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code959.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code959.extra 4))⟩]

private def edges959 : List (code959.Vertex × code959.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code959.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code959.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code959.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code959.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code959.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code959.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code959.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code959.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code959.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code959.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code959.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code959.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code959.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code959.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code959.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code959.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice948" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 948 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 948).take 12 = [[19, 288, 304, 561, 564], [19, 288, 304, 562, 563], [19, 288, 305, 560, 564], [19, 288, 305, 561, 563], [19, 288, 305, 562, 562], [19, 288, 306, 560, 563], [19, 288, 306, 561, 562], [19, 288, 307, 560, 562], [19, 288, 307, 561, 561], [19, 288, 308, 560, 561], [19, 289, 305, 560, 563], [19, 289, 305, 561, 562]] from by decide +kernel) <|
        scoresOn_cons_of_compact code948 adj948 witness948 scaled948 2 vertices948 edges948 [19, 288, 304, 561, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code949 adj949 witness949 scaled949 2 vertices949 edges949 [19, 288, 304, 562, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code950 adj950 witness950 scaled950 6 vertices950 edges950 [19, 288, 305, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code951 adj951 witness951 scaled951 2 vertices951 edges951 [19, 288, 305, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code952 adj952 witness952 scaled952 6 vertices952 edges952 [19, 288, 305, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code953 adj953 witness953 scaled953 2 vertices953 edges953 [19, 288, 306, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code954 adj954 witness954 scaled954 2 vertices954 edges954 [19, 288, 306, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code955 adj955 witness955 scaled955 6 vertices955 edges955 [19, 288, 307, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code956 adj956 witness956 scaled956 2 vertices956 edges956 [19, 288, 307, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code957 adj957 witness957 scaled957 2 vertices957 edges957 [19, 288, 308, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code958 adj958 witness958 scaled958 2 vertices958 edges958 [19, 289, 305, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code959 adj959 witness959 scaled959 2 vertices959 edges959 [19, 289, 305, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At948N12Extra
