/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0045To0050
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for five four-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK4From0045To0050

private def code45 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 0, 7].get⟩

private def adj45 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 4], [2, 5, 11], [1, 2], [3, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness45 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled45 : Vector Nat 12 := #v[0, 20, 48, 65, 0, 29, 21, 13, 9, 13, 21, 29]

private def vertices45 : Vector code45.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code45.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code45.extra 4))⟩]

private def edges45 : List (code45.Vertex × code45.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code45.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code45.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code45.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code45.extra 4))⟩, Sum.inl 3)]

private def code46 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 1, 6].get⟩

private def adj46 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 4, 5], [5, 6, 11], [1, 2], [2, 3], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness46 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled46 : Vector Nat 12 := #v[0, 10, 24, 33, 0, 28, 13, 8, 3, 3, 8, 13]

private def vertices46 : Vector code46.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code46.extra 4))⟩]

private def edges46 : List (code46.Vertex × code46.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code46.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code46.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code46.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code46.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code46.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code46.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code46.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code46.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code46.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code46.extra 4))⟩, Sum.inl 3)]

private def code47 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 2, 5].get⟩

private def adj47 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 4, 5], [6, 7, 11], [1, 2], [2, 6], [3, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness47 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (7, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (6, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled47 : Vector Nat 12 := #v[0, 20, 48, 64, 0, 56, 60, 22, 10, 4, 10, 22]

private def vertices47 : Vector code47.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code47.extra 4))⟩]

private def edges47 : List (code47.Vertex × code47.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code47.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code47.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code47.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code47.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code47.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code47.extra 4))⟩, Sum.inl 3)]

private def code48 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 3, 4].get⟩

private def adj48 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 4, 5], [7, 8, 11], [1, 2], [2, 6], [5, 7], [3, 6], [3, 9], [8, 10], [9, 11], [3, 10]]

private def witness48 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled48 : Vector Nat 12 := #v[0, 10, 24, 29, 0, 28, 30, 30, 8, 1, 1, 8]

private def vertices48 : Vector code48.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code48.extra 4))⟩]

private def edges48 : List (code48.Vertex × code48.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code48.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code48.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code48.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code48.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code48.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code48.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code48.extra 4))⟩, Sum.inl 3)]

private def code49 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 0, 1, 4, 3].get⟩

private def adj49 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 4, 5], [8, 9, 11], [1, 2], [2, 6], [5, 7], [6, 8], [3, 7], [3, 10], [9, 11], [3, 10]]

private def witness49 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (0, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (2, 2), (8, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled49 : Vector Nat 12 := #v[0, 20, 48, 49, 0, 56, 60, 60, 56, 9, 1, 9]

private def vertices49 : Vector code49.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code49.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code49.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code49.extra 4))⟩]

private def edges49 : List (code49.Vertex × code49.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code49.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code49.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code49.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code49.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code49.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code49.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code49.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code49.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code49.extra 4))⟩, Sum.inl 3)]

def keys : List (List Nat) := [
  [16, 288, 289, 560, 823],
  [16, 288, 289, 561, 822],
  [16, 288, 289, 562, 821],
  [16, 288, 289, 563, 820],
  [16, 288, 289, 564, 819]
]

macro "mostafaReplayScoreK4From0045To0050" : term =>
  `(show MostafaFinal.ScoresOn 4 keys from
      MostafaFourCore.scoresOn_cons_of_compact code45 adj45 witness45 scaled45 2 vertices45 edges45 [16, 288, 289, 560, 823]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code46 adj46 witness46 scaled46 1 vertices46 edges46 [16, 288, 289, 561, 822]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code47 adj47 witness47 scaled47 2 vertices47 edges47 [16, 288, 289, 562, 821]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code48 adj48 witness48 scaled48 1 vertices48 edges48 [16, 288, 289, 563, 820]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      MostafaFourCore.scoresOn_cons_of_compact code49 adj49 witness49 scaled49 2 vertices49 edges49 [16, 288, 289, 564, 819]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (MostafaCompact.predecessors_check_of_keyed _ _ _ _ (by decide +kernel)) (by decide +kernel)
        (by rw [← MostafaCompact.pairFirstScoresCheck_eq_scoresCheck]; decide +kernel)
        (by decide +kernel) <|
      (MostafaFourCore.scoresOn_nil 4))

end ScoreK4From0045To0050
