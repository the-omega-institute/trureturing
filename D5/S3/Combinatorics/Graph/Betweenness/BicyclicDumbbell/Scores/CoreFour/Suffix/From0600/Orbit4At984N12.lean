/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At984N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 984 through 995. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At984N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code984 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 0, 0, 1].get⟩

private def adj984 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 11], [1, 6], [2, 5, 9], [2, 4, 9], [3, 7], [6, 8], [7, 10], [4, 5], [8, 11], [2, 10]]

private def witness984 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (9, 1), (3, 1), (4, 1), (5, 1), (10, 2), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (8, 1), (2, 1), (3, 1), (4, 1), (9, 2), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (7, 1), (1, 1), (2, 1), (3, 1), (8, 2), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (1, 1), (6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (1, 1), (0, 1), (6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (6, 1), (0, 1), (1, 1), (2, 1), (7, 2), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (6, 2), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (5, 2), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (2, 2), (8, 2), (1, 1), (1, 1), (7, 2), (6, 2), (5, 2), (0, 1), (4, 2), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (0, 1)]]

private def scaled984 : Vector Nat 12 := #v[0, 20, 48, 36, 9, 9, 48, 56, 60, 0, 60, 56]

private theorem bfs984 : bfsCheck 12 (adjData adj984) (witnessData witness984) = true := Eq.refl true

private theorem scores984 : scoresCheck 12 2 (witnessData witness984) scaled984.toList = true := Eq.refl true

private theorem margin984 : marginCheck 12 (adjData adj984) scaled984.toList = true := Eq.refl true

private def vertices984 : Vector code984.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code984.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code984.extra 0))⟩]

private def edges984 : List (code984.Vertex × code984.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code984.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code984.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code984.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code984.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code984.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code984.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code984.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code984.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code984.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code984.extra 4))⟩, Sum.inl 3)]

private theorem increasing984 : MostafaCompact.increasing (vertices984.toList.map (vertexKey code984)) = true := Eq.refl true

private theorem verticesChecked984 : (letI := codeOrder code984; vertexVector code984.Vertex) = vertices984 :=
  vertexVector_of_increasing code984 vertices984 increasing984

private theorem edgesChecked984 : ((orderedEdges code984) == edges984) = true := Eq.refl true

private theorem adjRaw984 : ((predecessorsFrom code984 vertices984 edges984).toList == adj984.toList) = true := Eq.refl true

private theorem adjChecked984 : (letI := codeOrder code984; indexedPredecessors code984.graph) = adj984 := by
  rw [← predecessorsFrom_eq, verticesChecked984, beq_iff_eq.mp edgesChecked984]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw984)

private theorem serial984 : serialCode code984 = [23, 288, 304, 560, 561] := Eq.refl [23, 288, 304, 560, 561]

private theorem decoded984 : decodeKey 4 [23, 288, 304, 560, 561] = some code984 := by
  rw [← serial984]
  exact decodeKey_serial code984 (by decide) (by decide +kernel)

private def code985 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 0, 9].get⟩

private def adj985 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 3], [1, 3, 4], [1, 2, 12], [2, 5], [4, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness985 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled985 : Vector Nat 13 := #v[0, 22, 38, 38, 34, 30, 26, 22, 20, 22, 26, 30, 34]

private theorem bfs985 : bfsCheck 13 (adjData adj985) (witnessData witness985) = true := Eq.refl true

private theorem scores985 : scoresCheck 13 2 (witnessData witness985) scaled985.toList = true := Eq.refl true

private theorem margin985 : marginCheck 13 (adjData adj985) scaled985.toList = true := Eq.refl true

private def vertices985 : Vector code985.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code985.extra 4))⟩]

private def edges985 : List (code985.Vertex × code985.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code985.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code985.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code985.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code985.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code985.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code985.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code985.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code985.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code985.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code985.extra 4))⟩, Sum.inl 3)]

private theorem increasing985 : MostafaCompact.increasing (vertices985.toList.map (vertexKey code985)) = true := Eq.refl true

private theorem verticesChecked985 : (letI := codeOrder code985; vertexVector code985.Vertex) = vertices985 :=
  vertexVector_of_increasing code985 vertices985 increasing985

private theorem edgesChecked985 : ((orderedEdges code985) == edges985) = true := Eq.refl true

private theorem adjRaw985 : ((predecessorsFrom code985 vertices985 edges985).toList == adj985.toList) = true := Eq.refl true

private theorem adjChecked985 : (letI := codeOrder code985; indexedPredecessors code985.graph) = adj985 := by
  rw [← predecessorsFrom_eq, verticesChecked985, beq_iff_eq.mp edgesChecked985]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw985)

private theorem serial985 : serialCode code985 = [16, 288, 304, 560, 569] := Eq.refl [16, 288, 304, 560, 569]

private theorem decoded985 : decodeKey 4 [16, 288, 304, 560, 569] = some code985 := by
  rw [← serial985]
  exact decodeKey_serial code985 (by decide) (by decide +kernel)

private def code986 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 1, 8].get⟩

private def adj986 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 3], [1, 4, 5], [1, 4, 12], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness986 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled986 : Vector Nat 13 := #v[0, 32, 38, 38, 10, 32, 28, 24, 20, 20, 24, 28, 32]

private theorem bfs986 : bfsCheck 13 (adjData adj986) (witnessData witness986) = true := Eq.refl true

private theorem scores986 : scoresCheck 13 2 (witnessData witness986) scaled986.toList = true := Eq.refl true

private theorem margin986 : marginCheck 13 (adjData adj986) scaled986.toList = true := Eq.refl true

private def vertices986 : Vector code986.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code986.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code986.extra 4))⟩]

private def edges986 : List (code986.Vertex × code986.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code986.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code986.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code986.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code986.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code986.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code986.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code986.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code986.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code986.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code986.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code986.extra 4))⟩, Sum.inl 3)]

private theorem increasing986 : MostafaCompact.increasing (vertices986.toList.map (vertexKey code986)) = true := Eq.refl true

private theorem verticesChecked986 : (letI := codeOrder code986; vertexVector code986.Vertex) = vertices986 :=
  vertexVector_of_increasing code986 vertices986 increasing986

private theorem edgesChecked986 : ((orderedEdges code986) == edges986) = true := Eq.refl true

private theorem adjRaw986 : ((predecessorsFrom code986 vertices986 edges986).toList == adj986.toList) = true := Eq.refl true

private theorem adjChecked986 : (letI := codeOrder code986; indexedPredecessors code986.graph) = adj986 := by
  rw [← predecessorsFrom_eq, verticesChecked986, beq_iff_eq.mp edgesChecked986]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw986)

private theorem serial986 : serialCode code986 = [16, 288, 304, 561, 568] := Eq.refl [16, 288, 304, 561, 568]

private theorem decoded986 : decodeKey 4 [16, 288, 304, 561, 568] = some code986 := by
  rw [← serial986]
  exact decodeKey_serial code986 (by decide) (by decide +kernel)

private def code987 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 2, 7].get⟩

private def adj987 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 5, 12], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness987 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled987 : Vector Nat 13 := #v[0, 38, 41, 41, 8, 8, 31, 25, 19, 16, 19, 25, 31]

private theorem bfs987 : bfsCheck 13 (adjData adj987) (witnessData witness987) = true := Eq.refl true

private theorem scores987 : scoresCheck 13 2 (witnessData witness987) scaled987.toList = true := Eq.refl true

private theorem margin987 : marginCheck 13 (adjData adj987) scaled987.toList = true := Eq.refl true

private def vertices987 : Vector code987.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code987.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code987.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code987.extra 4))⟩]

private def edges987 : List (code987.Vertex × code987.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code987.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code987.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code987.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code987.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code987.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code987.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code987.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code987.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code987.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code987.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code987.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code987.extra 4))⟩, Sum.inl 3)]

private theorem increasing987 : MostafaCompact.increasing (vertices987.toList.map (vertexKey code987)) = true := Eq.refl true

private theorem verticesChecked987 : (letI := codeOrder code987; vertexVector code987.Vertex) = vertices987 :=
  vertexVector_of_increasing code987 vertices987 increasing987

private theorem edgesChecked987 : ((orderedEdges code987) == edges987) = true := Eq.refl true

private theorem adjRaw987 : ((predecessorsFrom code987 vertices987 edges987).toList == adj987.toList) = true := Eq.refl true

private theorem adjChecked987 : (letI := codeOrder code987; indexedPredecessors code987.graph) = adj987 := by
  rw [← predecessorsFrom_eq, verticesChecked987, beq_iff_eq.mp edgesChecked987]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw987)

private theorem serial987 : serialCode code987 = [16, 288, 304, 562, 567] := Eq.refl [16, 288, 304, 562, 567]

private theorem decoded987 : decodeKey 4 [16, 288, 304, 562, 567] = some code987 := by
  rw [← serial987]
  exact decodeKey_serial code987 (by decide) (by decide +kernel)

private def code988 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 3, 6].get⟩

private def adj988 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 6, 12], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness988 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled988 : Vector Nat 13 := #v[0, 40, 45, 45, 13, 8, 13, 28, 20, 14, 14, 20, 28]

private theorem bfs988 : bfsCheck 13 (adjData adj988) (witnessData witness988) = true := Eq.refl true

private theorem scores988 : scoresCheck 13 2 (witnessData witness988) scaled988.toList = true := Eq.refl true

private theorem margin988 : marginCheck 13 (adjData adj988) scaled988.toList = true := Eq.refl true

private def vertices988 : Vector code988.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code988.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code988.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code988.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code988.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code988.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code988.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code988.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code988.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code988.extra 4))⟩]

private def edges988 : List (code988.Vertex × code988.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code988.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code988.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code988.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code988.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code988.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code988.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code988.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code988.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code988.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code988.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code988.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code988.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code988.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code988.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code988.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code988.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code988.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code988.extra 4))⟩, Sum.inl 3)]

private theorem increasing988 : MostafaCompact.increasing (vertices988.toList.map (vertexKey code988)) = true := Eq.refl true

private theorem verticesChecked988 : (letI := codeOrder code988; vertexVector code988.Vertex) = vertices988 :=
  vertexVector_of_increasing code988 vertices988 increasing988

private theorem edgesChecked988 : ((orderedEdges code988) == edges988) = true := Eq.refl true

private theorem adjRaw988 : ((predecessorsFrom code988 vertices988 edges988).toList == adj988.toList) = true := Eq.refl true

private theorem adjChecked988 : (letI := codeOrder code988; indexedPredecessors code988.graph) = adj988 := by
  rw [← predecessorsFrom_eq, verticesChecked988, beq_iff_eq.mp edgesChecked988]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw988)

private theorem serial988 : serialCode code988 = [16, 288, 304, 563, 566] := Eq.refl [16, 288, 304, 563, 566]

private theorem decoded988 : decodeKey 4 [16, 288, 304, 563, 566] = some code988 := by
  rw [← serial988]
  exact decodeKey_serial code988 (by decide) (by decide +kernel)

private def code989 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 4, 5].get⟩

private def adj989 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 3], [1, 4, 8], [1, 7, 12], [2, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness989 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled989 : Vector Nat 13 := #v[0, 41, 47, 47, 18, 10, 10, 18, 24, 15, 11, 15, 24]

private theorem bfs989 : bfsCheck 13 (adjData adj989) (witnessData witness989) = true := Eq.refl true

private theorem scores989 : scoresCheck 13 2 (witnessData witness989) scaled989.toList = true := Eq.refl true

private theorem margin989 : marginCheck 13 (adjData adj989) scaled989.toList = true := Eq.refl true

private def vertices989 : Vector code989.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code989.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code989.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code989.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code989.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code989.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code989.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code989.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code989.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code989.extra 4))⟩]

private def edges989 : List (code989.Vertex × code989.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code989.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code989.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code989.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code989.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code989.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code989.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code989.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code989.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code989.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code989.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code989.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code989.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code989.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code989.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code989.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code989.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code989.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code989.extra 4))⟩, Sum.inl 3)]

private theorem increasing989 : MostafaCompact.increasing (vertices989.toList.map (vertexKey code989)) = true := Eq.refl true

private theorem verticesChecked989 : (letI := codeOrder code989; vertexVector code989.Vertex) = vertices989 :=
  vertexVector_of_increasing code989 vertices989 increasing989

private theorem edgesChecked989 : ((orderedEdges code989) == edges989) = true := Eq.refl true

private theorem adjRaw989 : ((predecessorsFrom code989 vertices989 edges989).toList == adj989.toList) = true := Eq.refl true

private theorem adjChecked989 : (letI := codeOrder code989; indexedPredecessors code989.graph) = adj989 := by
  rw [← predecessorsFrom_eq, verticesChecked989, beq_iff_eq.mp edgesChecked989]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw989)

private theorem serial989 : serialCode code989 = [16, 288, 304, 564, 565] := Eq.refl [16, 288, 304, 564, 565]

private theorem decoded989 : decodeKey 4 [16, 288, 304, 564, 565] = some code989 := by
  rw [← serial989]
  exact decodeKey_serial code989 (by decide) (by decide +kernel)

private def code990 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 0, 8].get⟩

private def adj990 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 4, 12], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness990 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (6, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 3), (6, 3), (5, 2), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled990 : Vector Nat 13 := #v[0, 80, 150, 132, 28, 104, 86, 68, 52, 50, 64, 82, 100]

private theorem bfs990 : bfsCheck 13 (adjData adj990) (witnessData witness990) = true := Eq.refl true

private theorem scores990 : scoresCheck 13 6 (witnessData witness990) scaled990.toList = true := Eq.refl true

private theorem margin990 : marginCheck 13 (adjData adj990) scaled990.toList = true := Eq.refl true

private def vertices990 : Vector code990.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code990.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code990.extra 4))⟩]

private def edges990 : List (code990.Vertex × code990.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code990.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code990.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code990.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code990.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code990.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code990.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code990.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code990.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code990.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code990.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code990.extra 4))⟩, Sum.inl 3)]

private theorem increasing990 : MostafaCompact.increasing (vertices990.toList.map (vertexKey code990)) = true := Eq.refl true

private theorem verticesChecked990 : (letI := codeOrder code990; vertexVector code990.Vertex) = vertices990 :=
  vertexVector_of_increasing code990 vertices990 increasing990

private theorem edgesChecked990 : ((orderedEdges code990) == edges990) = true := Eq.refl true

private theorem adjRaw990 : ((predecessorsFrom code990 vertices990 edges990).toList == adj990.toList) = true := Eq.refl true

private theorem adjChecked990 : (letI := codeOrder code990; indexedPredecessors code990.graph) = adj990 := by
  rw [← predecessorsFrom_eq, verticesChecked990, beq_iff_eq.mp edgesChecked990]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw990)

private theorem serial990 : serialCode code990 = [16, 288, 305, 560, 568] := Eq.refl [16, 288, 305, 560, 568]

private theorem decoded990 : decodeKey 4 [16, 288, 305, 560, 568] = some code990 := by
  rw [← serial990]
  exact decodeKey_serial code990 (by decide) (by decide +kernel)

private def code991 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 1, 7].get⟩

private def adj991 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 6], [4, 5, 12], [1, 3], [2, 3], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness991 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled991 : Vector Nat 13 := #v[0, 30, 42, 38, 16, 16, 32, 26, 20, 16, 18, 24, 30]

private theorem bfs991 : bfsCheck 13 (adjData adj991) (witnessData witness991) = true := Eq.refl true

private theorem scores991 : scoresCheck 13 2 (witnessData witness991) scaled991.toList = true := Eq.refl true

private theorem margin991 : marginCheck 13 (adjData adj991) scaled991.toList = true := Eq.refl true

private def vertices991 : Vector code991.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code991.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code991.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code991.extra 4))⟩]

private def edges991 : List (code991.Vertex × code991.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code991.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code991.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code991.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code991.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code991.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code991.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code991.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code991.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code991.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code991.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code991.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code991.extra 4))⟩, Sum.inl 3)]

private theorem increasing991 : MostafaCompact.increasing (vertices991.toList.map (vertexKey code991)) = true := Eq.refl true

private theorem verticesChecked991 : (letI := codeOrder code991; vertexVector code991.Vertex) = vertices991 :=
  vertexVector_of_increasing code991 vertices991 increasing991

private theorem edgesChecked991 : ((orderedEdges code991) == edges991) = true := Eq.refl true

private theorem adjRaw991 : ((predecessorsFrom code991 vertices991 edges991).toList == adj991.toList) = true := Eq.refl true

private theorem adjChecked991 : (letI := codeOrder code991; indexedPredecessors code991.graph) = adj991 := by
  rw [← predecessorsFrom_eq, verticesChecked991, beq_iff_eq.mp edgesChecked991]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw991)

private theorem serial991 : serialCode code991 = [16, 288, 305, 561, 567] := Eq.refl [16, 288, 305, 561, 567]

private theorem decoded991 : decodeKey 4 [16, 288, 305, 561, 567] = some code991 := by
  rw [← serial991]
  exact decodeKey_serial code991 (by decide) (by decide +kernel)

private def code992 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 2, 6].get⟩

private def adj992 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 6, 12], [1, 3], [2, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness992 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 3), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled992 : Vector Nat 13 := #v[0, 105, 128, 116, 63, 42, 39, 87, 67, 51, 48, 61, 81]

private theorem bfs992 : bfsCheck 13 (adjData adj992) (witnessData witness992) = true := Eq.refl true

private theorem scores992 : scoresCheck 13 6 (witnessData witness992) scaled992.toList = true := Eq.refl true

private theorem margin992 : marginCheck 13 (adjData adj992) scaled992.toList = true := Eq.refl true

private def vertices992 : Vector code992.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code992.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code992.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code992.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code992.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code992.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code992.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code992.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code992.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code992.extra 4))⟩]

private def edges992 : List (code992.Vertex × code992.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code992.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code992.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code992.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code992.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code992.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code992.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code992.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code992.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code992.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code992.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code992.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code992.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code992.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code992.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code992.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code992.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code992.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code992.extra 4))⟩, Sum.inl 3)]

private theorem increasing992 : MostafaCompact.increasing (vertices992.toList.map (vertexKey code992)) = true := Eq.refl true

private theorem verticesChecked992 : (letI := codeOrder code992; vertexVector code992.Vertex) = vertices992 :=
  vertexVector_of_increasing code992 vertices992 increasing992

private theorem edgesChecked992 : ((orderedEdges code992) == edges992) = true := Eq.refl true

private theorem adjRaw992 : ((predecessorsFrom code992 vertices992 edges992).toList == adj992.toList) = true := Eq.refl true

private theorem adjChecked992 : (letI := codeOrder code992; indexedPredecessors code992.graph) = adj992 := by
  rw [← predecessorsFrom_eq, verticesChecked992, beq_iff_eq.mp edgesChecked992]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw992)

private theorem serial992 : serialCode code992 = [16, 288, 305, 562, 566] := Eq.refl [16, 288, 305, 562, 566]

private theorem decoded992 : decodeKey 4 [16, 288, 305, 562, 566] = some code992 := by
  rw [← serial992]
  exact decodeKey_serial code992 (by decide) (by decide +kernel)

private def code993 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 3, 5].get⟩

private def adj993 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 7, 12], [1, 3], [2, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness993 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled993 : Vector Nat 13 := #v[0, 36, 43, 39, 22, 16, 12, 14, 25, 18, 14, 16, 23]

private theorem bfs993 : bfsCheck 13 (adjData adj993) (witnessData witness993) = true := Eq.refl true

private theorem scores993 : scoresCheck 13 2 (witnessData witness993) scaled993.toList = true := Eq.refl true

private theorem margin993 : marginCheck 13 (adjData adj993) scaled993.toList = true := Eq.refl true

private def vertices993 : Vector code993.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code993.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code993.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code993.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code993.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code993.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code993.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code993.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code993.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code993.extra 4))⟩]

private def edges993 : List (code993.Vertex × code993.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code993.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code993.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code993.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code993.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code993.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code993.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code993.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code993.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code993.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code993.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code993.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code993.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code993.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code993.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code993.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code993.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code993.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code993.extra 4))⟩, Sum.inl 3)]

private theorem increasing993 : MostafaCompact.increasing (vertices993.toList.map (vertexKey code993)) = true := Eq.refl true

private theorem verticesChecked993 : (letI := codeOrder code993; vertexVector code993.Vertex) = vertices993 :=
  vertexVector_of_increasing code993 vertices993 increasing993

private theorem edgesChecked993 : ((orderedEdges code993) == edges993) = true := Eq.refl true

private theorem adjRaw993 : ((predecessorsFrom code993 vertices993 edges993).toList == adj993.toList) = true := Eq.refl true

private theorem adjChecked993 : (letI := codeOrder code993; indexedPredecessors code993.graph) = adj993 := by
  rw [← predecessorsFrom_eq, verticesChecked993, beq_iff_eq.mp edgesChecked993]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw993)

private theorem serial993 : serialCode code993 = [16, 288, 305, 563, 565] := Eq.refl [16, 288, 305, 563, 565]

private theorem decoded993 : decodeKey 4 [16, 288, 305, 563, 565] = some code993 := by
  rw [← serial993]
  exact decodeKey_serial code993 (by decide) (by decide +kernel)

private def code994 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 4, 4].get⟩

private def adj994 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 5, 9], [4, 8, 12], [1, 3], [2, 6], [5, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [3, 11]]

private def witness994 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled994 : Vector Nat 13 := #v[0, 112, 134, 122, 70, 62, 43, 40, 56, 62, 43, 40, 56]

private theorem bfs994 : bfsCheck 13 (adjData adj994) (witnessData witness994) = true := Eq.refl true

private theorem scores994 : scoresCheck 13 6 (witnessData witness994) scaled994.toList = true := Eq.refl true

private theorem margin994 : marginCheck 13 (adjData adj994) scaled994.toList = true := Eq.refl true

private def vertices994 : Vector code994.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code994.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code994.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code994.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code994.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code994.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code994.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code994.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code994.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code994.extra 4))⟩]

private def edges994 : List (code994.Vertex × code994.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code994.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code994.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code994.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code994.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code994.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code994.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code994.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code994.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code994.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code994.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code994.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code994.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code994.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code994.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code994.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code994.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code994.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code994.extra 4))⟩, Sum.inl 3)]

private theorem increasing994 : MostafaCompact.increasing (vertices994.toList.map (vertexKey code994)) = true := Eq.refl true

private theorem verticesChecked994 : (letI := codeOrder code994; vertexVector code994.Vertex) = vertices994 :=
  vertexVector_of_increasing code994 vertices994 increasing994

private theorem edgesChecked994 : ((orderedEdges code994) == edges994) = true := Eq.refl true

private theorem adjRaw994 : ((predecessorsFrom code994 vertices994 edges994).toList == adj994.toList) = true := Eq.refl true

private theorem adjChecked994 : (letI := codeOrder code994; indexedPredecessors code994.graph) = adj994 := by
  rw [← predecessorsFrom_eq, verticesChecked994, beq_iff_eq.mp edgesChecked994]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw994)

private theorem serial994 : serialCode code994 = [16, 288, 305, 564, 564] := Eq.refl [16, 288, 305, 564, 564]

private theorem decoded994 : decodeKey 4 [16, 288, 305, 564, 564] = some code994 := by
  rw [← serial994]
  exact decodeKey_serial code994 (by decide) (by decide +kernel)

private def code995 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 0, 7].get⟩

private def adj995 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 5, 12], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [3, 11]]

private def witness995 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled995 : Vector Nat 13 := #v[0, 31, 57, 47, 4, 9, 33, 25, 17, 12, 15, 23, 31]

private theorem bfs995 : bfsCheck 13 (adjData adj995) (witnessData witness995) = true := Eq.refl true

private theorem scores995 : scoresCheck 13 2 (witnessData witness995) scaled995.toList = true := Eq.refl true

private theorem margin995 : marginCheck 13 (adjData adj995) scaled995.toList = true := Eq.refl true

private def vertices995 : Vector code995.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code995.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code995.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code995.extra 4))⟩]

private def edges995 : List (code995.Vertex × code995.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code995.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code995.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code995.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code995.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code995.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code995.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code995.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code995.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code995.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code995.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code995.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code995.extra 4))⟩, Sum.inl 3)]

private theorem increasing995 : MostafaCompact.increasing (vertices995.toList.map (vertexKey code995)) = true := Eq.refl true

private theorem verticesChecked995 : (letI := codeOrder code995; vertexVector code995.Vertex) = vertices995 :=
  vertexVector_of_increasing code995 vertices995 increasing995

private theorem edgesChecked995 : ((orderedEdges code995) == edges995) = true := Eq.refl true

private theorem adjRaw995 : ((predecessorsFrom code995 vertices995 edges995).toList == adj995.toList) = true := Eq.refl true

private theorem adjChecked995 : (letI := codeOrder code995; indexedPredecessors code995.graph) = adj995 := by
  rw [← predecessorsFrom_eq, verticesChecked995, beq_iff_eq.mp edgesChecked995]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw995)

private theorem serial995 : serialCode code995 = [16, 288, 306, 560, 567] := Eq.refl [16, 288, 306, 560, 567]

private theorem decoded995 : decodeKey 4 [16, 288, 306, 560, 567] = some code995 := by
  rw [← serial995]
  exact decodeKey_serial code995 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 984).take 12 = [[23, 288, 304, 560, 561], [16, 288, 304, 560, 569], [16, 288, 304, 561, 568], [16, 288, 304, 562, 567], [16, 288, 304, 563, 566], [16, 288, 304, 564, 565], [16, 288, 305, 560, 568], [16, 288, 305, 561, 567], [16, 288, 305, 562, 566], [16, 288, 305, 563, 565], [16, 288, 305, 564, 564], [16, 288, 306, 560, 567]] :=
  Eq.refl [[23, 288, 304, 560, 561], [16, 288, 304, 560, 569], [16, 288, 304, 561, 568], [16, 288, 304, 562, 567], [16, 288, 304, 563, 566], [16, 288, 304, 564, 565], [16, 288, 305, 560, 568], [16, 288, 305, 561, 567], [16, 288, 305, 562, 566], [16, 288, 305, 563, 565], [16, 288, 305, 564, 564], [16, 288, 306, 560, 567]]

theorem slice984 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 984 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded984 (MostafaFinal.strict_of_compact code984 adj984 witness984
    scaled984 2 adjChecked984.symm bfs984 scores984 margin984)
  (scoresOn_cons decoded985 (MostafaFinal.strict_of_compact code985 adj985 witness985
    scaled985 2 adjChecked985.symm bfs985 scores985 margin985)
  (scoresOn_cons decoded986 (MostafaFinal.strict_of_compact code986 adj986 witness986
    scaled986 2 adjChecked986.symm bfs986 scores986 margin986)
  (scoresOn_cons decoded987 (MostafaFinal.strict_of_compact code987 adj987 witness987
    scaled987 2 adjChecked987.symm bfs987 scores987 margin987)
  (scoresOn_cons decoded988 (MostafaFinal.strict_of_compact code988 adj988 witness988
    scaled988 2 adjChecked988.symm bfs988 scores988 margin988)
  (scoresOn_cons decoded989 (MostafaFinal.strict_of_compact code989 adj989 witness989
    scaled989 2 adjChecked989.symm bfs989 scores989 margin989)
  (scoresOn_cons decoded990 (MostafaFinal.strict_of_compact code990 adj990 witness990
    scaled990 6 adjChecked990.symm bfs990 scores990 margin990)
  (scoresOn_cons decoded991 (MostafaFinal.strict_of_compact code991 adj991 witness991
    scaled991 2 adjChecked991.symm bfs991 scores991 margin991)
  (scoresOn_cons decoded992 (MostafaFinal.strict_of_compact code992 adj992 witness992
    scaled992 6 adjChecked992.symm bfs992 scores992 margin992)
  (scoresOn_cons decoded993 (MostafaFinal.strict_of_compact code993 adj993 witness993
    scaled993 2 adjChecked993.symm bfs993 scores993 margin993)
  (scoresOn_cons decoded994 (MostafaFinal.strict_of_compact code994 adj994 witness994
    scaled994 6 adjChecked994.symm bfs994 scores994 margin994)
  (scoresOn_cons decoded995 (MostafaFinal.strict_of_compact code995 adj995 witness995
    scaled995 2 adjChecked995.symm bfs995 scores995 margin995)
  (scoresOn_nil 4)))))))))))))

end Orbit4At984N12
