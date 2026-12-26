/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At780N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 780 through 791. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At780N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code780 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 2, 2].get⟩

private def adj780 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 8, 10], [2, 6], [4, 5], [3, 8], [4, 7], [3, 10], [4, 9]]

private def witness780 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled780 : Vector Nat 11 := #v[0, 18, 40, 32, 16, 14, 12, 10, 6, 10, 6]

private def vertices780 : Vector code780.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code780.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code780.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code780.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code780.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code780.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code780.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code780.extra 4))⟩]

private def edges780 : List (code780.Vertex × code780.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code780.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code780.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code780.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code780.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code780.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code780.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code780.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code780.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code780.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code780.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code780.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code780.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code780.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code780.extra 4))⟩, Sum.inl 3)]

private def code781 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 0, 3].get⟩

private def adj781 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 7, 10], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [4, 9]]

private def witness781 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled781 : Vector Nat 11 := #v[0, 18, 42, 39, 27, 11, 7, 10, 10, 2, 6]

private def vertices781 : Vector code781.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code781.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code781.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code781.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code781.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code781.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code781.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code781.extra 4))⟩]

private def edges781 : List (code781.Vertex × code781.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code781.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code781.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code781.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code781.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code781.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code781.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code781.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code781.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code781.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code781.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code781.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code781.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code781.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code781.extra 4))⟩, Sum.inl 3)]

private def code782 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 1, 2].get⟩

private def adj782 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [7, 8, 10], [2, 6], [5, 7], [4, 6], [3, 4], [3, 10], [4, 9]]

private def witness782 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled782 : Vector Nat 11 := #v[0, 18, 42, 32, 16, 15, 11, 10, 10, 9, 5]

private def vertices782 : Vector code782.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code782.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code782.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code782.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code782.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code782.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code782.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code782.extra 4))⟩]

private def edges782 : List (code782.Vertex × code782.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code782.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code782.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code782.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code782.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code782.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code782.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code782.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code782.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code782.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code782.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code782.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code782.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code782.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code782.extra 4))⟩, Sum.inl 3)]

private def code783 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 0, 2].get⟩

private def adj783 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 8, 10], [2, 6], [5, 7], [6, 8], [4, 7], [3, 10], [4, 9]]

private def witness783 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled783 : Vector Nat 11 := #v[0, 18, 44, 35, 25, 16, 10, 8, 12, 5, 3]

private def vertices783 : Vector code783.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code783.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code783.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code783.extra 4))⟩]

private def edges783 : List (code783.Vertex × code783.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code783.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code783.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code783.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code783.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code783.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code783.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code783.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code783.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code783.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code783.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code783.extra 4))⟩, Sum.inl 3)]

private def code784 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 1, 1].get⟩

private def adj784 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 10], [8, 9, 10], [2, 6], [5, 7], [6, 8], [4, 7], [3, 4], [3, 4]]

private def witness784 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 3), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 3), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 3), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 3), (5, 3), (4, 3), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled784 : Vector Nat 11 := #v[0, 54, 132, 91, 55, 56, 40, 32, 36, 25, 25]

private def vertices784 : Vector code784.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code784.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code784.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code784.extra 4))⟩]

private def edges784 : List (code784.Vertex × code784.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code784.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code784.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code784.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code784.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code784.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code784.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code784.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code784.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code784.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code784.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code784.extra 4))⟩, Sum.inl 3)]

private def code785 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 0, 1].get⟩

private def adj785 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 9, 10], [2, 6], [5, 7], [6, 8], [7, 9], [4, 8], [3, 4]]

private def witness785 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled785 : Vector Nat 11 := #v[0, 18, 45, 29, 21, 21, 15, 11, 11, 15, 0]

private def vertices785 : Vector code785.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code785.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code785.extra 4))⟩]

private def edges785 : List (code785.Vertex × code785.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code785.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code785.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code785.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code785.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code785.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code785.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code785.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code785.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code785.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code785.extra 4))⟩, Sum.inl 3)]

private def code786 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 0, 4].get⟩

private def adj786 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 6, 10], [2, 5], [3, 8], [7, 9], [8, 10], [5, 9]]

private def witness786 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled786 : Vector Nat 11 := #v[0, 18, 34, 29, 18, 29, 18, 14, 5, 5, 14]

private def vertices786 : Vector code786.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code786.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code786.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code786.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code786.extra 4))⟩]

private def edges786 : List (code786.Vertex × code786.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code786.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code786.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code786.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code786.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code786.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code786.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code786.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code786.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code786.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code786.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code786.extra 4))⟩, Sum.inl 3)]

private def code787 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 1, 3].get⟩

private def adj787 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [6, 7, 10], [2, 5], [3, 5], [3, 9], [8, 10], [5, 9]]

private def witness787 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (4, 3), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled787 : Vector Nat 11 := #v[0, 54, 112, 77, 59, 77, 59, 22, 29, 16, 29]

private def vertices787 : Vector code787.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code787.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code787.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code787.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code787.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code787.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code787.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code787.extra 4))⟩]

private def edges787 : List (code787.Vertex × code787.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code787.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code787.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code787.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code787.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code787.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code787.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code787.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code787.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code787.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code787.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code787.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code787.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code787.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code787.extra 4))⟩, Sum.inl 3)]

private def code788 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 2, 2].get⟩

private def adj788 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 8, 10], [2, 5], [3, 8], [5, 7], [3, 10], [5, 9]]

private def witness788 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled788 : Vector Nat 11 := #v[0, 18, 38, 24, 20, 24, 20, 6, 6, 6, 6]

private def vertices788 : Vector code788.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code788.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code788.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code788.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code788.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code788.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code788.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code788.extra 4))⟩]

private def edges788 : List (code788.Vertex × code788.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code788.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code788.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code788.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code788.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code788.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code788.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code788.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code788.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code788.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code788.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code788.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code788.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code788.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code788.extra 4))⟩, Sum.inl 3)]

private def code789 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 0, 3].get⟩

private def adj789 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 7, 10], [2, 7], [5, 6], [3, 9], [8, 10], [5, 9]]

private def witness789 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled789 : Vector Nat 11 := #v[0, 18, 37, 33, 26, 25, 13, 14, 10, 2, 6]

private def vertices789 : Vector code789.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code789.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code789.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code789.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code789.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code789.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code789.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code789.extra 4))⟩]

private def edges789 : List (code789.Vertex × code789.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code789.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code789.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code789.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code789.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code789.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code789.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code789.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code789.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code789.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code789.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code789.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code789.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code789.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code789.extra 4))⟩, Sum.inl 3)]

private def code790 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 1, 2].get⟩

private def adj790 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [7, 8, 10], [2, 7], [5, 6], [3, 5], [3, 10], [5, 9]]

private def witness790 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled790 : Vector Nat 11 := #v[0, 18, 39, 26, 24, 18, 17, 16, 6, 7, 5]

private def vertices790 : Vector code790.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code790.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code790.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code790.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code790.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code790.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code790.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code790.extra 4))⟩]

private def edges790 : List (code790.Vertex × code790.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code790.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code790.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code790.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code790.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code790.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code790.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code790.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code790.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code790.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code790.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code790.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code790.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code790.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code790.extra 4))⟩, Sum.inl 3)]

private def code791 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 0, 2].get⟩

private def adj791 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 8, 10], [2, 7], [6, 8], [5, 7], [3, 10], [5, 9]]

private def witness791 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled791 : Vector Nat 11 := #v[0, 18, 40, 31, 28, 21, 14, 12, 12, 5, 3]

private def vertices791 : Vector code791.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code791.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code791.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code791.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code791.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code791.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code791.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code791.extra 4))⟩]

private def edges791 : List (code791.Vertex × code791.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code791.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code791.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code791.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code791.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code791.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code791.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code791.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code791.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code791.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code791.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code791.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code791.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code791.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code791.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice780" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 780 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 780).take 12 = [[17, 288, 306, 562, 562], [17, 288, 307, 560, 563], [17, 288, 307, 561, 562], [17, 288, 308, 560, 562], [17, 288, 308, 561, 561], [17, 288, 309, 560, 561], [17, 289, 305, 560, 564], [17, 289, 305, 561, 563], [17, 289, 305, 562, 562], [17, 289, 306, 560, 563], [17, 289, 306, 561, 562], [17, 289, 307, 560, 562]] from by decide +kernel) <|
        scoresOn_cons_of_compact code780 adj780 witness780 scaled780 2 vertices780 edges780 [17, 288, 306, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code781 adj781 witness781 scaled781 2 vertices781 edges781 [17, 288, 307, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code782 adj782 witness782 scaled782 2 vertices782 edges782 [17, 288, 307, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code783 adj783 witness783 scaled783 2 vertices783 edges783 [17, 288, 308, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code784 adj784 witness784 scaled784 6 vertices784 edges784 [17, 288, 308, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code785 adj785 witness785 scaled785 2 vertices785 edges785 [17, 288, 309, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code786 adj786 witness786 scaled786 2 vertices786 edges786 [17, 289, 305, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code787 adj787 witness787 scaled787 6 vertices787 edges787 [17, 289, 305, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code788 adj788 witness788 scaled788 2 vertices788 edges788 [17, 289, 305, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code789 adj789 witness789 scaled789 2 vertices789 edges789 [17, 289, 306, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code790 adj790 witness790 scaled790 2 vertices790 edges790 [17, 289, 306, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code791 adj791 witness791 scaled791 2 vertices791 edges791 [17, 289, 307, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At780N12Extra
