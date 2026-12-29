/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At828N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 828 through 839. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At828N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code828 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 1, 1].get⟩

private def adj828 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 9, 10], [7, 9, 10], [3, 8], [2, 5], [2, 6], [4, 5], [4, 5]]

private def witness828 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 2), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 2), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 2), (0, 1)]]

private def scaled828 : Vector Nat 11 := #v[0, 18, 52, 32, 25, 5, 42, 12, 48, 1, 1]

private def vertices828 : Vector code828.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code828.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code828.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code828.extra 4))⟩]

private def edges828 : List (code828.Vertex × code828.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code828.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code828.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code828.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code828.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code828.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code828.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code828.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code828.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code828.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code828.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code828.extra 4))⟩, Sum.inl 3)]

private def code829 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 2, 0, 1].get⟩

private def adj829 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 8, 10], [3, 9], [2, 8], [5, 7], [2, 6], [4, 5]]

private def witness829 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (4, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (0, 1)]]

private def scaled829 : Vector Nat 11 := #v[0, 18, 53, 32, 25, 5, 42, 12, 3, 48, 0]

private def vertices829 : Vector code829.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code829.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code829.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code829.extra 4))⟩]

private def edges829 : List (code829.Vertex × code829.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code829.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code829.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code829.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code829.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code829.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code829.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code829.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code829.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code829.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code829.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code829.extra 4))⟩, Sum.inl 3)]

private def code830 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 0, 1].get⟩

private def adj830 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 6, 10], [2, 4], [4, 8, 10], [3, 9], [2, 6], [2, 7], [4, 6]]

private def witness830 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (0, 1)]]

private def scaled830 : Vector Nat 11 := #v[0, 18, 52, 32, 10, 18, 10, 42, 18, 48, 0]

private def vertices830 : Vector code830.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code830.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code830.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code830.extra 4))⟩]

private def edges830 : List (code830.Vertex × code830.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code830.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code830.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code830.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code830.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code830.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code830.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code830.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code830.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code830.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code830.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code830.extra 4))⟩, Sum.inl 3)]

private def code831 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 0, 2].get⟩

private def adj831 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 8], [1, 6], [2, 5, 9], [2, 4, 10], [3, 7], [6, 8], [2, 7], [4, 10], [5, 9]]

private def witness831 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (5, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (4, 1), (7, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (3, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 2), (1, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled831 : Vector Nat 11 := #v[0, 18, 48, 32, 15, 15, 42, 48, 50, 1, 1]

private def vertices831 : Vector code831.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code831.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code831.extra 4))⟩]

private def edges831 : List (code831.Vertex × code831.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code831.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code831.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code831.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code831.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code831.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code831.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code831.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code831.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code831.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code831.extra 4))⟩, Sum.inl 3)]

private def code832 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 1, 1].get⟩

private def adj832 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 9], [1, 6], [2, 8, 10], [2, 8, 10], [3, 7], [6, 9], [4, 5], [2, 7], [4, 5]]

private def witness832 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 2), (5, 1), (8, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 2), (4, 1), (7, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 2), (3, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 3), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 3), (0, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 2), (1, 1), (4, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (1, 1), (5, 2), (4, 2), (0, 1), (3, 2), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (1, 1), (5, 2), (4, 2), (2, 2), (3, 2), (0, 1)]]

private def scaled832 : Vector Nat 11 := #v[0, 54, 146, 96, 45, 45, 126, 144, 2, 150, 2]

private def vertices832 : Vector code832.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code832.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code832.extra 4))⟩]

private def edges832 : List (code832.Vertex × code832.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code832.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code832.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code832.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code832.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code832.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code832.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code832.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code832.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code832.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code832.extra 4))⟩, Sum.inl 3)]

private def code833 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 0, 1].get⟩

private def adj833 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 7, 10], [3, 8], [2, 5], [6, 9], [2, 8], [4, 5]]

private def witness833 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 2), (3, 1), (7, 1), (4, 1), (5, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 2), (2, 1), (6, 1), (3, 1), (4, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 2), (1, 1), (5, 1), (2, 1), (3, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (0, 1), (5, 2), (1, 1), (4, 2), (3, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (0, 1), (4, 1), (1, 1), (2, 1), (5, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (1, 1), (3, 1), (0, 1), (1, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (0, 1)]]

private def scaled833 : Vector Nat 11 := #v[0, 18, 49, 32, 21, 3, 42, 7, 48, 50, 0]

private def vertices833 : Vector code833.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code833.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code833.extra 4))⟩]

private def edges833 : List (code833.Vertex × code833.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code833.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code833.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code833.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code833.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code833.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code833.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code833.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code833.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code833.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code833.extra 4))⟩, Sum.inl 3)]

private def code834 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 0, 1].get⟩

private def adj834 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 10], [1, 6], [2, 5, 9], [2, 4, 9], [3, 7], [6, 8], [7, 10], [4, 5], [2, 8]]

private def witness834 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (5, 1), (9, 2), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (4, 1), (8, 2), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (3, 1), (7, 2), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 1), (6, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (1, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (1, 1), (6, 2), (5, 2), (4, 2), (0, 1), (3, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 2), (0, 1)]]

private def scaled834 : Vector Nat 11 := #v[0, 18, 42, 32, 8, 8, 42, 48, 50, 0, 48]

private def vertices834 : Vector code834.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code834.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code834.extra 0))⟩]

private def edges834 : List (code834.Vertex × code834.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code834.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code834.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code834.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code834.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code834.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code834.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code834.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code834.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code834.extra 4))⟩, Sum.inl 3)]

private def code835 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 0, 8].get⟩

private def adj835 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 3, 4], [1, 2, 11], [2, 5], [4, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness835 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (5, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled835 : Vector Nat 12 := #v[0, 20, 32, 32, 28, 24, 20, 16, 16, 20, 24, 28]

private def vertices835 : Vector code835.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code835.extra 4))⟩]

private def edges835 : List (code835.Vertex × code835.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code835.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code835.extra 4))⟩, Sum.inl 3)]

private def code836 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 1, 7].get⟩

private def adj836 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 5], [1, 4, 11], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness836 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (3, 1), (5, 3), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 1), (4, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 3), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled836 : Vector Nat 12 := #v[0, 86, 99, 99, 26, 79, 65, 51, 44, 51, 65, 79]

private def vertices836 : Vector code836.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code836.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code836.extra 4))⟩]

private def edges836 : List (code836.Vertex × code836.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code836.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code836.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code836.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code836.extra 4))⟩, Sum.inl 3)]

private def code837 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 2, 6].get⟩

private def adj837 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 5, 11], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness837 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled837 : Vector Nat 12 := #v[0, 32, 34, 34, 7, 7, 24, 18, 13, 13, 18, 24]

private def vertices837 : Vector code837.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code837.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code837.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code837.extra 4))⟩]

private def edges837 : List (code837.Vertex × code837.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code837.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code837.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code837.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code837.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code837.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code837.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code837.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code837.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code837.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code837.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code837.extra 4))⟩, Sum.inl 3)]

private def code838 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 3, 5].get⟩

private def adj838 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 6, 11], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness838 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 3), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (5, 3), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled838 : Vector Nat 12 := #v[0, 103, 113, 113, 35, 22, 35, 63, 41, 31, 41, 63]

private def vertices838 : Vector code838.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code838.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code838.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code838.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code838.extra 4))⟩]

private def edges838 : List (code838.Vertex × code838.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code838.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code838.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code838.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code838.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code838.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code838.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code838.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code838.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code838.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code838.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code838.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code838.extra 4))⟩, Sum.inl 3)]

private def code839 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 4, 4].get⟩

private def adj839 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 3], [1, 4, 8], [1, 7, 11], [2, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [3, 10]]

private def witness839 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled839 : Vector Nat 12 := #v[0, 34, 38, 38, 16, 9, 9, 16, 16, 9, 9, 16]

private def vertices839 : Vector code839.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code839.extra 4))⟩]

private def edges839 : List (code839.Vertex × code839.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code839.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code839.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code839.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code839.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code839.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code839.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code839.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code839.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code839.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code839.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice828" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 828 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 828).take 12 = [[20, 288, 305, 561, 561], [20, 288, 306, 560, 561], [20, 289, 305, 560, 561], [21, 288, 304, 560, 562], [21, 288, 304, 561, 561], [21, 288, 305, 560, 561], [22, 288, 304, 560, 561], [16, 288, 304, 560, 568], [16, 288, 304, 561, 567], [16, 288, 304, 562, 566], [16, 288, 304, 563, 565], [16, 288, 304, 564, 564]] from by decide +kernel) <|
        scoresOn_cons_of_compact code828 adj828 witness828 scaled828 2 vertices828 edges828 [20, 288, 305, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code829 adj829 witness829 scaled829 2 vertices829 edges829 [20, 288, 306, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code830 adj830 witness830 scaled830 2 vertices830 edges830 [20, 289, 305, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code831 adj831 witness831 scaled831 2 vertices831 edges831 [21, 288, 304, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code832 adj832 witness832 scaled832 6 vertices832 edges832 [21, 288, 304, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code833 adj833 witness833 scaled833 2 vertices833 edges833 [21, 288, 305, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code834 adj834 witness834 scaled834 2 vertices834 edges834 [22, 288, 304, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code835 adj835 witness835 scaled835 2 vertices835 edges835 [16, 288, 304, 560, 568]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code836 adj836 witness836 scaled836 6 vertices836 edges836 [16, 288, 304, 561, 567]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code837 adj837 witness837 scaled837 2 vertices837 edges837 [16, 288, 304, 562, 566]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code838 adj838 witness838 scaled838 6 vertices838 edges838 [16, 288, 304, 563, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code839 adj839 witness839 scaled839 2 vertices839 edges839 [16, 288, 304, 564, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At828N12
