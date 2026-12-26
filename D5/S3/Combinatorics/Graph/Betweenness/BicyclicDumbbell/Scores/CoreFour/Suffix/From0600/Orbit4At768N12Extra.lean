/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At768N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 768 through 779. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At768N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code768 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 1, 1].get⟩

private def adj768 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [5, 9, 10], [1, 5], [8, 9, 10], [2, 3], [1, 7], [6, 8], [4, 7], [2, 4], [2, 4]]

private def witness768 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 2), (4, 2), (0, 1), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 2), (4, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled768 : Vector Nat 11 := #v[0, 30, 23, 22, 19, 22, 18, 18, 18, 6, 6]

private def vertices768 : Vector code768.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code768.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code768.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code768.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code768.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code768.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code768.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code768.extra 4))⟩]

private def edges768 : List (code768.Vertex × code768.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code768.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code768.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code768.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code768.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code768.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code768.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code768.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code768.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code768.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code768.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code768.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code768.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code768.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code768.extra 4))⟩, Sum.inl 3)]

private def code769 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 0, 1].get⟩

private def adj769 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 6], [4, 5, 10], [1, 5], [2, 9, 10], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 4]]

private def witness769 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled769 : Vector Nat 11 := #v[0, 31, 23, 23, 19, 23, 18, 17, 17, 17, 0]

private def vertices769 : Vector code769.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code769.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code769.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code769.extra 4))⟩]

private def edges769 : List (code769.Vertex × code769.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code769.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code769.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code769.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code769.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code769.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code769.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code769.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code769.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code769.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code769.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code769.extra 4))⟩, Sum.inl 3)]

private def code770 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 0, 1].get⟩

private def adj770 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 7], [4, 6, 10], [1, 5], [2, 9, 10], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 4]]

private def witness770 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled770 : Vector Nat 11 := #v[0, 30, 20, 20, 20, 20, 20, 20, 20, 20, 0]

private def vertices770 : Vector code770.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code770.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code770.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code770.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code770.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code770.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code770.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code770.extra 4))⟩]

private def edges770 : List (code770.Vertex × code770.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code770.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code770.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code770.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code770.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code770.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code770.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code770.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code770.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code770.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code770.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code770.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code770.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code770.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code770.extra 4))⟩, Sum.inl 3)]

private def code771 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 0, 6].get⟩

private def adj771 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 4, 5], [2, 3, 10], [3, 6], [5, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness771 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled771 : Vector Nat 11 := #v[0, 18, 32, 27, 27, 21, 15, 9, 9, 15, 21]

private def vertices771 : Vector code771.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code771.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code771.extra 4))⟩]

private def edges771 : List (code771.Vertex × code771.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code771.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code771.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code771.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code771.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code771.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code771.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code771.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code771.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code771.extra 4))⟩, Sum.inl 3)]

private def code772 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 1, 5].get⟩

private def adj772 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 6], [2, 5, 10], [3, 4], [3, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness772 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 3), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled772 : Vector Nat 11 := #v[0, 54, 111, 83, 83, 15, 54, 34, 24, 34, 54]

private def vertices772 : Vector code772.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code772.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code772.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code772.extra 4))⟩]

private def edges772 : List (code772.Vertex × code772.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code772.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code772.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code772.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code772.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code772.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code772.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code772.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code772.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code772.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code772.extra 4))⟩, Sum.inl 3)]

private def code773 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 2, 4].get⟩

private def adj773 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 6, 10], [3, 6], [4, 5], [3, 8], [7, 9], [8, 10], [4, 9]]

private def witness773 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled773 : Vector Nat 11 := #v[0, 18, 38, 28, 28, 5, 5, 14, 7, 7, 14]

private def vertices773 : Vector code773.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code773.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code773.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code773.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code773.extra 4))⟩]

private def edges773 : List (code773.Vertex × code773.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code773.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code773.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code773.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code773.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code773.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code773.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code773.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code773.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code773.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code773.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code773.extra 4))⟩, Sum.inl 3)]

private def code774 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 3, 3].get⟩

private def adj774 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 7, 10], [3, 6], [5, 7], [4, 6], [3, 9], [8, 10], [4, 9]]

private def witness774 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled774 : Vector Nat 11 := #v[0, 54, 118, 89, 89, 29, 16, 29, 29, 16, 29]

private def vertices774 : Vector code774.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code774.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code774.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code774.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code774.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code774.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code774.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code774.extra 4))⟩]

private def edges774 : List (code774.Vertex × code774.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code774.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code774.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code774.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code774.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code774.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code774.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code774.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code774.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code774.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code774.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code774.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code774.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code774.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code774.extra 4))⟩, Sum.inl 3)]

private def code775 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 0, 5].get⟩

private def adj775 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 5, 10], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness775 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled775 : Vector Nat 11 := #v[0, 18, 35, 37, 27, 9, 20, 12, 6, 8, 16]

private def vertices775 : Vector code775.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code775.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code775.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code775.extra 4))⟩]

private def edges775 : List (code775.Vertex × code775.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code775.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code775.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code775.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code775.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code775.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code775.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code775.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code775.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code775.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code775.extra 4))⟩, Sum.inl 3)]

private def code776 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 1, 4].get⟩

private def adj776 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [5, 6, 10], [2, 4], [3, 4], [3, 8], [7, 9], [8, 10], [4, 9]]

private def witness776 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled776 : Vector Nat 11 := #v[0, 18, 37, 30, 22, 15, 6, 16, 9, 7, 12]

private def vertices776 : Vector code776.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code776.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code776.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code776.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code776.extra 4))⟩]

private def edges776 : List (code776.Vertex × code776.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code776.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code776.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code776.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code776.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code776.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code776.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code776.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code776.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code776.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code776.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code776.extra 4))⟩, Sum.inl 3)]

private def code777 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 2, 3].get⟩

private def adj777 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 7, 10], [2, 4], [3, 7], [4, 6], [3, 9], [8, 10], [4, 9]]

private def witness777 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled777 : Vector Nat 11 := #v[0, 18, 38, 30, 22, 16, 8, 6, 12, 6, 8]

private def vertices777 : Vector code777.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code777.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code777.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code777.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code777.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code777.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code777.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code777.extra 4))⟩]

private def edges777 : List (code777.Vertex × code777.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code777.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code777.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code777.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code777.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code777.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code777.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code777.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code777.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code777.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code777.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code777.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code777.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code777.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code777.extra 4))⟩, Sum.inl 3)]

private def code778 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 0, 4].get⟩

private def adj778 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 6, 10], [2, 6], [4, 5], [3, 8], [7, 9], [8, 10], [4, 9]]

private def witness778 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled778 : Vector Nat 11 := #v[0, 18, 38, 41, 27, 6, 6, 16, 7, 5, 12]

private def vertices778 : Vector code778.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code778.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code778.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code778.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code778.extra 4))⟩]

private def edges778 : List (code778.Vertex × code778.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code778.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code778.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code778.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code778.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code778.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code778.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code778.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code778.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code778.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code778.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code778.extra 4))⟩, Sum.inl 3)]

private def code779 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 1, 3].get⟩

private def adj779 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [6, 7, 10], [2, 6], [4, 5], [3, 4], [3, 9], [8, 10], [4, 9]]

private def witness779 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 3), (5, 3), (4, 3), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled779 : Vector Nat 11 := #v[0, 54, 119, 103, 61, 38, 33, 32, 39, 20, 23]

private def vertices779 : Vector code779.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code779.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code779.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code779.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code779.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code779.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code779.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code779.extra 4))⟩]

private def edges779 : List (code779.Vertex × code779.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code779.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code779.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code779.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code779.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code779.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code779.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code779.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code779.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code779.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code779.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code779.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code779.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code779.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code779.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice768" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 768 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 768).take 12 = [[16, 290, 307, 561, 561], [16, 290, 308, 560, 561], [16, 291, 307, 560, 561], [17, 288, 304, 560, 566], [17, 288, 304, 561, 565], [17, 288, 304, 562, 564], [17, 288, 304, 563, 563], [17, 288, 305, 560, 565], [17, 288, 305, 561, 564], [17, 288, 305, 562, 563], [17, 288, 306, 560, 564], [17, 288, 306, 561, 563]] from by decide +kernel) <|
        scoresOn_cons_of_compact code768 adj768 witness768 scaled768 2 vertices768 edges768 [16, 290, 307, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code769 adj769 witness769 scaled769 2 vertices769 edges769 [16, 290, 308, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code770 adj770 witness770 scaled770 2 vertices770 edges770 [16, 291, 307, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code771 adj771 witness771 scaled771 2 vertices771 edges771 [17, 288, 304, 560, 566]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code772 adj772 witness772 scaled772 6 vertices772 edges772 [17, 288, 304, 561, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code773 adj773 witness773 scaled773 2 vertices773 edges773 [17, 288, 304, 562, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code774 adj774 witness774 scaled774 6 vertices774 edges774 [17, 288, 304, 563, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code775 adj775 witness775 scaled775 2 vertices775 edges775 [17, 288, 305, 560, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code776 adj776 witness776 scaled776 2 vertices776 edges776 [17, 288, 305, 561, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code777 adj777 witness777 scaled777 2 vertices777 edges777 [17, 288, 305, 562, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code778 adj778 witness778 scaled778 2 vertices778 edges778 [17, 288, 306, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code779 adj779 witness779 scaled779 6 vertices779 edges779 [17, 288, 306, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At768N12Extra
