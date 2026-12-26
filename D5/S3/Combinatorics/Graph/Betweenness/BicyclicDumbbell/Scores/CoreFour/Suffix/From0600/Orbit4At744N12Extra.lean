/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At744N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Supply compact score witnesses for four-core representatives 744 through 755. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis

open MostafaLeaf MostafaSubdivision
open MostafaFourCore

namespace Orbit4At744N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code744 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 1, 4].get⟩

private def adj744 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 6, 7], [5, 6, 10], [1, 5], [3, 4], [2, 3], [2, 8], [7, 9], [8, 10], [3, 9]]

private def witness744 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled744 : Vector Nat 11 := #v[0, 27, 33, 25, 10, 11, 12, 16, 10, 8, 12]

private def vertices744 : Vector code744.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code744.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code744.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code744.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code744.extra 4))⟩]

private def edges744 : List (code744.Vertex × code744.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code744.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code744.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code744.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code744.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code744.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code744.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code744.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code744.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code744.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code744.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code744.extra 4))⟩, Sum.inl 3)]

private def code745 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 2, 3].get⟩

private def adj745 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 7, 10], [1, 5], [3, 4], [2, 7], [3, 6], [2, 9], [8, 10], [3, 9]]

private def witness745 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled745 : Vector Nat 11 := #v[0, 28, 30, 22, 13, 13, 10, 8, 13, 9, 10]

private def vertices745 : Vector code745.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code745.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code745.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code745.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code745.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code745.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code745.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code745.extra 4))⟩]

private def edges745 : List (code745.Vertex × code745.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code745.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code745.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code745.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code745.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code745.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code745.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code745.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code745.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code745.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code745.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code745.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code745.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code745.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code745.extra 4))⟩, Sum.inl 3)]

private def code746 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 0, 4].get⟩

private def adj746 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 6, 10], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [3, 9]]

private def witness746 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled746 : Vector Nat 11 := #v[0, 90, 119, 98, 26, 20, 36, 45, 20, 17, 39]

private def vertices746 : Vector code746.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code746.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code746.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code746.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code746.extra 4))⟩]

private def edges746 : List (code746.Vertex × code746.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code746.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code746.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code746.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code746.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code746.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code746.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code746.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code746.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code746.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code746.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code746.extra 4))⟩, Sum.inl 3)]

private def code747 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 1, 3].get⟩

private def adj747 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 7, 8], [6, 7, 10], [1, 5], [4, 6], [3, 5], [2, 3], [2, 9], [8, 10], [3, 9]]

private def witness747 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled747 : Vector Nat 11 := #v[0, 30, 33, 24, 12, 10, 12, 13, 12, 7, 9]

private def vertices747 : Vector code747.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code747.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code747.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code747.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code747.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code747.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code747.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code747.extra 4))⟩]

private def edges747 : List (code747.Vertex × code747.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code747.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code747.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code747.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code747.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code747.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code747.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code747.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code747.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code747.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code747.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code747.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code747.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code747.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code747.extra 4))⟩, Sum.inl 3)]

private def code748 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 2, 2].get⟩

private def adj748 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 8, 10], [1, 5], [4, 6], [3, 5], [2, 8], [3, 7], [2, 10], [3, 9]]

private def witness748 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 3), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 3), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 3), (4, 3), (3, 2), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled748 : Vector Nat 11 := #v[0, 92, 92, 64, 42, 36, 40, 33, 27, 33, 27]

private def vertices748 : Vector code748.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code748.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code748.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code748.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code748.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code748.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code748.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code748.extra 4))⟩]

private def edges748 : List (code748.Vertex × code748.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code748.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code748.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code748.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code748.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code748.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code748.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code748.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code748.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code748.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code748.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code748.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code748.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code748.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code748.extra 4))⟩, Sum.inl 3)]

private def code749 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 0, 3].get⟩

private def adj749 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 7, 10], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [3, 9]]

private def witness749 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled749 : Vector Nat 11 := #v[0, 33, 37, 31, 13, 8, 9, 15, 9, 2, 7]

private def vertices749 : Vector code749.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code749.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code749.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code749.extra 4))⟩]

private def edges749 : List (code749.Vertex × code749.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code749.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code749.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code749.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code749.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code749.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code749.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code749.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code749.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code749.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code749.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code749.extra 4))⟩, Sum.inl 3)]

private def code750 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 1, 2].get⟩

private def adj750 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 8, 9], [7, 8, 10], [1, 5], [4, 6], [5, 7], [3, 6], [2, 3], [2, 10], [3, 9]]

private def witness750 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled750 : Vector Nat 11 := #v[0, 33, 30, 22, 16, 12, 12, 15, 12, 8, 6]

private def vertices750 : Vector code750.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code750.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code750.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code750.extra 4))⟩]

private def edges750 : List (code750.Vertex × code750.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code750.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code750.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code750.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code750.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code750.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code750.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code750.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code750.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code750.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code750.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code750.extra 4))⟩, Sum.inl 3)]

private def code751 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 0, 2].get⟩

private def adj751 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 8, 10], [1, 5], [4, 6], [5, 7], [6, 8], [3, 7], [2, 10], [3, 9]]

private def witness751 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled751 : Vector Nat 11 := #v[0, 105, 101, 86, 54, 38, 32, 39, 54, 14, 11]

private def vertices751 : Vector code751.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code751.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code751.extra 4))⟩]

private def edges751 : List (code751.Vertex × code751.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code751.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code751.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code751.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code751.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code751.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code751.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code751.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code751.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code751.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code751.extra 4))⟩, Sum.inl 3)]

private def code752 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 1, 1].get⟩

private def adj752 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 9, 10], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [3, 7], [2, 3]]

private def witness752 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 2), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 2), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled752 : Vector Nat 11 := #v[0, 34, 27, 21, 20, 16, 14, 14, 8, 16, 8]

private def vertices752 : Vector code752.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code752.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code752.extra 4))⟩]

private def edges752 : List (code752.Vertex × code752.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code752.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code752.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code752.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code752.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code752.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code752.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code752.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code752.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code752.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code752.extra 4))⟩, Sum.inl 3)]

private def code753 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 0, 1].get⟩

private def adj753 : Vector (List (Fin 11)) 11 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 9, 10], [1, 5], [4, 6], [5, 7], [6, 8], [7, 10], [2, 3], [3, 8]]

private def witness753 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled753 : Vector Nat 11 := #v[0, 35, 27, 23, 21, 17, 14, 13, 15, 0, 19]

private def vertices753 : Vector code753.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code753.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code753.extra 2))⟩]

private def edges753 : List (code753.Vertex × code753.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code753.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code753.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code753.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code753.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code753.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code753.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code753.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code753.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code753.extra 4))⟩, Sum.inl 3)]

private def code754 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 0, 5].get⟩

private def adj754 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 5, 10], [1, 4], [2, 7], [6, 8], [7, 9], [8, 10], [4, 9]]

private def witness754 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled754 : Vector Nat 11 := #v[0, 20, 32, 14, 32, 14, 18, 10, 6, 10, 18]

private def vertices754 : Vector code754.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code754.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code754.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code754.extra 4))⟩]

private def edges754 : List (code754.Vertex × code754.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code754.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code754.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code754.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code754.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code754.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code754.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code754.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code754.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code754.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code754.extra 4))⟩, Sum.inl 3)]

private def code755 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 1, 4].get⟩

private def adj755 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [5, 6, 10], [1, 4], [2, 4], [2, 8], [7, 9], [8, 10], [4, 9]]

private def witness755 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled755 : Vector Nat 11 := #v[0, 24, 28, 16, 28, 16, 10, 14, 8, 8, 14]

private def vertices755 : Vector code755.Vertex 11 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code755.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code755.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code755.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code755.extra 4))⟩]

private def edges755 : List (code755.Vertex × code755.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code755.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code755.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code755.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code755.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code755.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code755.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code755.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code755.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code755.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code755.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code755.extra 4))⟩, Sum.inl 3)]

macro "mostafaFourCoreSlice744" : term =>
  `(show ScoresOnRange 4 MostafaK4Gap.exportedKeys4 744 12 from
      scoresOnRange_of_ordered (show (MostafaK4Gap.exportedKeys4.drop 744).take 12 = [[16, 288, 306, 561, 564], [16, 288, 306, 562, 563], [16, 288, 307, 560, 564], [16, 288, 307, 561, 563], [16, 288, 307, 562, 562], [16, 288, 308, 560, 563], [16, 288, 308, 561, 562], [16, 288, 309, 560, 562], [16, 288, 309, 561, 561], [16, 288, 310, 560, 561], [16, 289, 305, 560, 565], [16, 289, 305, 561, 564]] from by decide +kernel) <|
        scoresOn_cons_of_compact code744 adj744 witness744 scaled744 2 vertices744 edges744 [16, 288, 306, 561, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code745 adj745 witness745 scaled745 2 vertices745 edges745 [16, 288, 306, 562, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code746 adj746 witness746 scaled746 6 vertices746 edges746 [16, 288, 307, 560, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code747 adj747 witness747 scaled747 2 vertices747 edges747 [16, 288, 307, 561, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code748 adj748 witness748 scaled748 6 vertices748 edges748 [16, 288, 307, 562, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code749 adj749 witness749 scaled749 2 vertices749 edges749 [16, 288, 308, 560, 563]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code750 adj750 witness750 scaled750 2 vertices750 edges750 [16, 288, 308, 561, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code751 adj751 witness751 scaled751 6 vertices751 edges751 [16, 288, 309, 560, 562]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code752 adj752 witness752 scaled752 2 vertices752 edges752 [16, 288, 309, 561, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code753 adj753 witness753 scaled753 2 vertices753 edges753 [16, 288, 310, 560, 561]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code754 adj754 witness754 scaled754 2 vertices754 edges754 [16, 289, 305, 560, 565]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        scoresOn_cons_of_compact code755 adj755 witness755 scaled755 2 vertices755 edges755 [16, 289, 305, 561, 564]
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
          (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
          (by decide +kernel) <|
        (scoresOn_nil 4))

end Orbit4At744N12Extra
