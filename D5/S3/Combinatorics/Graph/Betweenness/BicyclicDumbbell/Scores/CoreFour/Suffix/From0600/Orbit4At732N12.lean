/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At732N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 732 through 743. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At732N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code732 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 1, 1].get⟩

private def adj732 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 9], [2, 8, 9], [3, 7], [2, 6], [4, 5], [4, 5]]

private def witness732 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 2), (7, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 3), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 2), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (1, 1), (4, 2), (3, 2), (0, 1), (2, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (1, 1), (4, 2), (3, 2), (2, 2), (0, 1)]]

private def scaled732 : Vector Nat 10 := #v[0, 48, 122, 84, 39, 39, 108, 120, 2, 2]

private def vertices732 : Vector code732.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code732.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code732.extra 4))⟩]

private def edges732 : List (code732.Vertex × code732.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code732.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code732.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code732.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code732.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code732.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code732.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code732.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code732.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code732.extra 4))⟩, Sum.inl 3)]

private def code733 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 0, 1].get⟩

private def adj733 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 5, 9], [4, 7, 9], [3, 8], [2, 5], [2, 6], [4, 5]]

private def witness733 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (3, 1), (6, 1), (4, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (2, 1), (5, 1), (3, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (1, 1), (4, 1), (2, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (2, 1), (1, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (1, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1)]]

private def scaled733 : Vector Nat 10 := #v[0, 16, 41, 28, 18, 3, 36, 6, 40, 0]

private def vertices733 : Vector code733.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code733.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code733.extra 4))⟩]

private def edges733 : List (code733.Vertex × code733.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code733.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code733.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code733.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code733.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code733.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code733.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code733.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code733.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code733.extra 4))⟩, Sum.inl 3)]

private def code734 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 0, 1].get⟩

private def adj734 : Vector (List (Fin 10)) 10 := #v[[1], [0, 3], [4, 5, 8], [1, 6], [2, 5, 9], [2, 4, 9], [3, 7], [6, 8], [2, 7], [4, 5]]

private def witness734 : Vector (Vector (ℕ × ℕ) 10) 10 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (5, 1), (8, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (4, 1), (7, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (3, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (1, 1), (5, 2), (4, 2), (3, 2), (0, 1)]]

private def scaled734 : Vector Nat 10 := #v[0, 16, 36, 28, 7, 7, 36, 40, 40, 0]

private def vertices734 : Vector code734.Vertex 10 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code734.extra 4))⟩]

private def edges734 : List (code734.Vertex × code734.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code734.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code734.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code734.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code734.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code734.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code734.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code734.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code734.extra 4))⟩, Sum.inl 3)]

private def code735 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 0, 7].get⟩

private def adj735 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 3, 4], [1, 2, 10], [2, 5], [4, 6], [5, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness735 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled735 : Vector Nat 11 := #v[0, 18, 26, 26, 22, 18, 14, 12, 14, 18, 22]

private def vertices735 : Vector code735.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code735.extra 4))⟩]

private def edges735 : List (code735.Vertex × code735.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code735.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code735.extra 4))⟩, Sum.inl 3)]

private def code736 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 1, 6].get⟩

private def adj736 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 4, 5], [1, 4, 10], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness736 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled736 : Vector Nat 11 := #v[0, 24, 26, 26, 6, 20, 16, 12, 12, 16, 20]

private def vertices736 : Vector code736.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code736.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code736.extra 4))⟩]

private def edges736 : List (code736.Vertex × code736.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code736.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code736.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code736.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code736.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code736.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code736.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code736.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code736.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code736.extra 4))⟩, Sum.inl 3)]

private def code737 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 2, 5].get⟩

private def adj737 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 5, 10], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness737 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled737 : Vector Nat 11 := #v[0, 27, 28, 28, 6, 6, 18, 12, 9, 12, 18]

private def vertices737 : Vector code737.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code737.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code737.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code737.extra 4))⟩]

private def edges737 : List (code737.Vertex × code737.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code737.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code737.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code737.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code737.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code737.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code737.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code737.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code737.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code737.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code737.extra 4))⟩, Sum.inl 3)]

private def code738 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 3, 4].get⟩

private def adj738 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 6, 10], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [3, 9]]

private def witness738 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled738 : Vector Nat 11 := #v[0, 28, 30, 30, 10, 6, 10, 14, 8, 8, 14]

private def vertices738 : Vector code738.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code738.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code738.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code738.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code738.extra 4))⟩]

private def edges738 : List (code738.Vertex × code738.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code738.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code738.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code738.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code738.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code738.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code738.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code738.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code738.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code738.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code738.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code738.extra 4))⟩, Sum.inl 3)]

private def code739 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 0, 6].get⟩

private def adj739 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 4, 10], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness739 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 3), (5, 3), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled739 : Vector Nat 11 := #v[0, 65, 105, 90, 22, 65, 47, 31, 29, 43, 61]

private def vertices739 : Vector code739.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code739.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code739.extra 4))⟩]

private def edges739 : List (code739.Vertex × code739.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code739.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code739.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code739.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code739.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code739.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code739.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code739.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code739.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code739.extra 4))⟩, Sum.inl 3)]

private def code740 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 1, 5].get⟩

private def adj740 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 5, 6], [4, 5, 10], [1, 3], [2, 3], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness740 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled740 : Vector Nat 11 := #v[0, 24, 29, 25, 12, 9, 19, 13, 9, 11, 17]

private def vertices740 : Vector code740.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code740.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code740.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code740.extra 4))⟩]

private def edges740 : List (code740.Vertex × code740.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code740.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code740.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code740.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code740.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code740.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code740.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code740.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code740.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code740.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code740.extra 4))⟩, Sum.inl 3)]

private def code741 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 2, 4].get⟩

private def adj741 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 6, 10], [1, 3], [2, 6], [3, 5], [2, 8], [7, 9], [8, 10], [3, 9]]

private def witness741 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 3), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled741 : Vector Nat 11 := #v[0, 79, 88, 76, 43, 28, 25, 47, 31, 28, 41]

private def vertices741 : Vector code741.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code741.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code741.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code741.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code741.extra 4))⟩]

private def edges741 : List (code741.Vertex × code741.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code741.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code741.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code741.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code741.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code741.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code741.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code741.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code741.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code741.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code741.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code741.extra 4))⟩, Sum.inl 3)]

private def code742 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 3, 3].get⟩

private def adj742 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 7, 10], [1, 3], [2, 6], [5, 7], [3, 6], [2, 9], [8, 10], [3, 9]]

private def witness742 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled742 : Vector Nat 11 := #v[0, 26, 29, 25, 14, 12, 8, 10, 12, 8, 10]

private def vertices742 : Vector code742.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code742.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code742.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code742.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code742.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code742.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code742.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code742.extra 4))⟩]

private def edges742 : List (code742.Vertex × code742.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code742.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code742.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code742.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code742.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code742.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code742.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code742.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code742.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code742.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code742.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code742.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code742.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code742.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code742.extra 4))⟩, Sum.inl 3)]

private def code743 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 0, 5].get⟩

private def adj743 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 5, 10], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [3, 9]]

private def witness743 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled743 : Vector Nat 11 := #v[0, 25, 39, 31, 4, 7, 19, 11, 6, 9, 17]

private def vertices743 : Vector code743.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code743.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code743.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code743.extra 4))⟩]

private def edges743 : List (code743.Vertex × code743.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code743.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code743.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code743.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code743.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code743.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code743.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code743.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code743.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code743.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code743.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice732" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 732 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 732).take 12 = [[20, 288, 304, 561, 561], [20, 288, 305, 560, 561], [21, 288, 304, 560, 561], [16, 288, 304, 560, 567], [16, 288, 304, 561, 566], [16, 288, 304, 562, 565], [16, 288, 304, 563, 564], [16, 288, 305, 560, 566], [16, 288, 305, 561, 565], [16, 288, 305, 562, 564], [16, 288, 305, 563, 563], [16, 288, 306, 560, 565]] from by decide +kernel) <|
        scoresOn_cons_of_compact code732 adj732 witness732 scaled732 6 vertices732 edges732 [20, 288, 304, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code733 adj733 witness733 scaled733 2 vertices733 edges733 [20, 288, 305, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code734 adj734 witness734 scaled734 2 vertices734 edges734 [21, 288, 304, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code735 adj735 witness735 scaled735 2 vertices735 edges735 [16, 288, 304, 560, 567]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code736 adj736 witness736 scaled736 2 vertices736 edges736 [16, 288, 304, 561, 566]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code737 adj737 witness737 scaled737 2 vertices737 edges737 [16, 288, 304, 562, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code738 adj738 witness738 scaled738 2 vertices738 edges738 [16, 288, 304, 563, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code739 adj739 witness739 scaled739 6 vertices739 edges739 [16, 288, 305, 560, 566]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code740 adj740 witness740 scaled740 2 vertices740 edges740 [16, 288, 305, 561, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code741 adj741 witness741 scaled741 6 vertices741 edges741 [16, 288, 305, 562, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code742 adj742 witness742 scaled742 2 vertices742 edges742 [16, 288, 305, 563, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code743 adj743 witness743 scaled743 2 vertices743 edges743 [16, 288, 306, 560, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At732N12
