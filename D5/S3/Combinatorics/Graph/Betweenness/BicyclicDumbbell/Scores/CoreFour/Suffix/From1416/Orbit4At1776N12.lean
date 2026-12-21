/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1776N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1776 through 1787. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1776N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1776 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 4, 1, 1].get⟩

private def adj1776 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 13], [1, 6], [2, 12, 14], [11, 12, 14], [3, 10], [2, 8], [7, 9], [8, 11], [6, 13], [5, 9], [4, 5], [2, 10], [4, 5]]

private def witness1776 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (9, 2), (3, 1), (7, 1), (8, 1), (9, 1), (4, 1), (10, 3), (8, 1), (5, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (8, 2), (2, 1), (6, 1), (7, 1), (8, 1), (3, 1), (9, 3), (7, 1), (4, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 3), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (7, 2), (1, 1), (5, 1), (6, 1), (7, 1), (2, 1), (8, 3), (6, 1), (3, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 2), (4, 1), (2, 1), (3, 1), (4, 3), (3, 1), (3, 2), (1, 1), (2, 1), (1, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 2), (0, 1), (6, 2), (4, 3), (3, 1), (2, 1), (5, 2), (1, 1), (1, 1), (4, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (6, 2), (0, 1), (4, 1), (5, 1), (6, 1), (1, 1), (7, 3), (5, 1), (2, 1), (5, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 3), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 2), (3, 1), (4, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (4, 3), (2, 1), (6, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1), (0, 1), (6, 3), (4, 1), (1, 1), (4, 1)], #v[(10, 3), (9, 3), (4, 3), (8, 3), (3, 2), (1, 1), (7, 3), (3, 1), (2, 1), (1, 1), (6, 3), (0, 1), (2, 1), (5, 3), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (3, 1), (4, 2), (3, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (5, 3), (3, 1), (0, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (3, 1), (4, 2), (3, 1), (4, 1), (2, 1), (2, 2), (3, 1), (0, 1)]]

private def scaled1776 : Vector Nat 15 := #v[0, 78, 324, 144, 179, 71, 198, 112, 72, 40, 240, 36, 45, 270, 45]

private theorem bfs1776 : bfsCheck 15 (adjData adj1776) (witnessData witness1776) = true := Eq.refl true

private theorem scores1776 : scoresCheck 15 6 (witnessData witness1776) scaled1776.toList = true := Eq.refl true

private theorem margin1776 : marginCheck 15 (adjData adj1776) scaled1776.toList = true := Eq.refl true

private def vertices1776 : Vector code1776.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1776.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1776.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1776.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1776.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1776.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1776.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1776.extra 0))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1776.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1776.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1776.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1776.extra 4))⟩]

private def edges1776 : List (code1776.Vertex × code1776.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1776.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1776.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1776.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1776.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1776.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1776.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1776.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1776.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1776.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1776.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1776.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1776.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1776.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1776.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1776.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1776.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1776.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1776.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1776.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1776.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1776.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1776.extra 4))⟩, Sum.inl 3)]

private theorem increasing1776 : MostafaCompact.increasing (vertices1776.toList.map (vertexKey code1776)) = true := Eq.refl true

private theorem verticesChecked1776 : (letI := codeOrder code1776; vertexVector code1776.Vertex) = vertices1776 :=
  vertexVector_of_increasing code1776 vertices1776 increasing1776

private theorem edgesChecked1776 : ((orderedEdges code1776) == edges1776) = true := Eq.refl true

private theorem adjRaw1776 : ((predecessorsFrom code1776 vertices1776 edges1776).toList == adj1776.toList) = true := Eq.refl true

private theorem adjChecked1776 : (letI := codeOrder code1776; indexedPredecessors code1776.graph) = adj1776 := by
  rw [← predecessorsFrom_eq, verticesChecked1776, beq_iff_eq.mp edgesChecked1776]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1776)

private theorem serial1776 : serialCode code1776 = [21, 288, 308, 561, 561] := Eq.refl [21, 288, 308, 561, 561]

private theorem decoded1776 : decodeKey 4 [21, 288, 308, 561, 561] = some code1776 := by
  rw [← serial1776]
  exact decodeKey_serial code1776 (by decide) (by decide +kernel)

private def code1777 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 1, 0, 4].get⟩

private def adj1777 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 11], [2, 4], [4, 8, 14], [3, 9], [2, 6], [7, 10], [2, 9], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1777 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (5, 1), (9, 1), (10, 1), (10, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (4, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (2, 1), (6, 1), (3, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (2, 1), (3, 1), (3, 2), (7, 1), (4, 2), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (3, 2), (4, 2), (2, 1), (7, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1777 : Vector Nat 15 := #v[0, 26, 98, 48, 45, 42, 45, 66, 42, 80, 90, 22, 5, 5, 22]

private theorem bfs1777 : bfsCheck 15 (adjData adj1777) (witnessData witness1777) = true := Eq.refl true

private theorem scores1777 : scoresCheck 15 2 (witnessData witness1777) scaled1777.toList = true := Eq.refl true

private theorem margin1777 : marginCheck 15 (adjData adj1777) scaled1777.toList = true := Eq.refl true

private def vertices1777 : Vector code1777.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1777.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1777.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1777.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1777.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1777.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1777.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1777.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1777.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1777.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1777.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1777.extra 4))⟩]

private def edges1777 : List (code1777.Vertex × code1777.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1777.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1777.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1777.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1777.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1777.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1777.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1777.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1777.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1777.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1777.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1777.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1777.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1777.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1777.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1777.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1777.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1777.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1777.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1777.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1777.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1777.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1777.extra 4))⟩, Sum.inl 3)]

private theorem increasing1777 : MostafaCompact.increasing (vertices1777.toList.map (vertexKey code1777)) = true := Eq.refl true

private theorem verticesChecked1777 : (letI := codeOrder code1777; vertexVector code1777.Vertex) = vertices1777 :=
  vertexVector_of_increasing code1777 vertices1777 increasing1777

private theorem edgesChecked1777 : ((orderedEdges code1777) == edges1777) = true := Eq.refl true

private theorem adjRaw1777 : ((predecessorsFrom code1777 vertices1777 edges1777).toList == adj1777.toList) = true := Eq.refl true

private theorem adjChecked1777 : (letI := codeOrder code1777; indexedPredecessors code1777.graph) = adj1777 := by
  rw [← predecessorsFrom_eq, verticesChecked1777, beq_iff_eq.mp edgesChecked1777]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1777)

private theorem serial1777 : serialCode code1777 = [21, 289, 305, 560, 564] := Eq.refl [21, 289, 305, 560, 564]

private theorem decoded1777 : decodeKey 4 [21, 289, 305, 560, 564] = some code1777 := by
  rw [← serial1777]
  exact decodeKey_serial code1777 (by decide) (by decide +kernel)

private def code1778 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 1, 1, 3].get⟩

private def adj1778 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 10, 12], [2, 4], [8, 10, 14], [3, 9], [2, 6], [7, 11], [4, 6], [2, 9], [4, 13], [12, 14], [6, 13]]

private def witness1778 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (9, 2), (5, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (8, 2), (4, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (7, 2), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 2), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (3, 2), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (3, 2), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (6, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 2), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (0, 1), (4, 2), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (3, 2), (6, 1), (4, 3), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (2, 1), (3, 1), (2, 1), (7, 2), (3, 1), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 2), (4, 3), (1, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1778 : Vector Nat 15 := #v[0, 78, 304, 144, 125, 131, 125, 198, 131, 240, 22, 270, 41, 16, 41]

private theorem bfs1778 : bfsCheck 15 (adjData adj1778) (witnessData witness1778) = true := Eq.refl true

private theorem scores1778 : scoresCheck 15 6 (witnessData witness1778) scaled1778.toList = true := Eq.refl true

private theorem margin1778 : marginCheck 15 (adjData adj1778) scaled1778.toList = true := Eq.refl true

private def vertices1778 : Vector code1778.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1778.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1778.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1778.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1778.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1778.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1778.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1778.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1778.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1778.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1778.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1778.extra 4))⟩]

private def edges1778 : List (code1778.Vertex × code1778.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1778.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1778.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1778.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1778.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1778.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1778.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1778.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1778.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1778.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1778.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1778.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1778.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1778.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1778.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1778.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1778.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1778.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1778.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1778.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1778.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1778.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1778.extra 4))⟩, Sum.inl 3)]

private theorem increasing1778 : MostafaCompact.increasing (vertices1778.toList.map (vertexKey code1778)) = true := Eq.refl true

private theorem verticesChecked1778 : (letI := codeOrder code1778; vertexVector code1778.Vertex) = vertices1778 :=
  vertexVector_of_increasing code1778 vertices1778 increasing1778

private theorem edgesChecked1778 : ((orderedEdges code1778) == edges1778) = true := Eq.refl true

private theorem adjRaw1778 : ((predecessorsFrom code1778 vertices1778 edges1778).toList == adj1778.toList) = true := Eq.refl true

private theorem adjChecked1778 : (letI := codeOrder code1778; indexedPredecessors code1778.graph) = adj1778 := by
  rw [← predecessorsFrom_eq, verticesChecked1778, beq_iff_eq.mp edgesChecked1778]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1778)

private theorem serial1778 : serialCode code1778 = [21, 289, 305, 561, 563] := Eq.refl [21, 289, 305, 561, 563]

private theorem decoded1778 : decodeKey 4 [21, 289, 305, 561, 563] = some code1778 := by
  rw [← serial1778]
  exact decodeKey_serial code1778 (by decide) (by decide +kernel)

private def code1779 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 1, 2, 2].get⟩

private def adj1779 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 12], [1, 7], [5, 10, 13], [2, 4], [8, 11, 14], [3, 9], [2, 6], [7, 12], [4, 11], [6, 10], [2, 9], [4, 14], [6, 13]]

private def witness1779 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (9, 1), (9, 1), (5, 1), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (8, 1), (8, 1), (4, 1), (8, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (7, 1), (7, 1), (3, 1), (7, 1), (7, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (3, 2), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (3, 1), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (6, 1), (6, 1), (2, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (5, 1), (5, 1), (1, 1), (5, 1), (5, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (2, 1), (6, 1), (3, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (0, 1), (4, 1), (4, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (2, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 2), (4, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 2), (2, 1), (4, 1), (1, 1), (0, 1)]]

private def scaled1779 : Vector Nat 15 := #v[0, 26, 102, 48, 40, 44, 40, 66, 44, 80, 6, 6, 90, 6, 6]

private theorem bfs1779 : bfsCheck 15 (adjData adj1779) (witnessData witness1779) = true := Eq.refl true

private theorem scores1779 : scoresCheck 15 2 (witnessData witness1779) scaled1779.toList = true := Eq.refl true

private theorem margin1779 : marginCheck 15 (adjData adj1779) scaled1779.toList = true := Eq.refl true

private def vertices1779 : Vector code1779.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1779.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1779.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1779.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1779.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1779.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1779.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1779.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1779.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1779.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1779.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1779.extra 4))⟩]

private def edges1779 : List (code1779.Vertex × code1779.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1779.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1779.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1779.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1779.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1779.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1779.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1779.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1779.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1779.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1779.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1779.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1779.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1779.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1779.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1779.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1779.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1779.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1779.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1779.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1779.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1779.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1779.extra 4))⟩, Sum.inl 3)]

private theorem increasing1779 : MostafaCompact.increasing (vertices1779.toList.map (vertexKey code1779)) = true := Eq.refl true

private theorem verticesChecked1779 : (letI := codeOrder code1779; vertexVector code1779.Vertex) = vertices1779 :=
  vertexVector_of_increasing code1779 vertices1779 increasing1779

private theorem edgesChecked1779 : ((orderedEdges code1779) == edges1779) = true := Eq.refl true

private theorem adjRaw1779 : ((predecessorsFrom code1779 vertices1779 edges1779).toList == adj1779.toList) = true := Eq.refl true

private theorem adjChecked1779 : (letI := codeOrder code1779; indexedPredecessors code1779.graph) = adj1779 := by
  rw [← predecessorsFrom_eq, verticesChecked1779, beq_iff_eq.mp edgesChecked1779]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1779)

private theorem serial1779 : serialCode code1779 = [21, 289, 305, 562, 562] := Eq.refl [21, 289, 305, 562, 562]

private theorem decoded1779 : decodeKey 4 [21, 289, 305, 562, 562] = some code1779 := by
  rw [← serial1779]
  exact decodeKey_serial code1779 (by decide) (by decide +kernel)

private def code1780 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 2, 0, 3].get⟩

private def adj1780 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 6, 12], [2, 4], [4, 9, 14], [3, 10], [2, 9], [6, 8], [7, 11], [2, 10], [4, 13], [12, 14], [6, 13]]

private def witness1780 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (9, 2), (3, 1), (7, 1), (8, 1), (4, 1), (5, 1), (9, 1), (10, 1), (10, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (8, 2), (2, 1), (6, 1), (7, 1), (3, 1), (4, 1), (8, 1), (9, 1), (9, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (7, 2), (1, 1), (5, 1), (6, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (1, 1), (5, 1), (3, 2), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (0, 1), (6, 2), (2, 1), (1, 1), (5, 2), (4, 2), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 2), (0, 1), (4, 1), (5, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 2), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (3, 2), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 2), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (2, 1), (6, 1), (4, 2), (3, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (2, 1), (3, 1), (2, 1), (7, 1), (4, 1), (3, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (2, 1), (3, 1), (1, 1), (7, 2), (3, 1), (2, 1), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1780 : Vector Nat 15 := #v[0, 26, 101, 48, 57, 58, 33, 66, 29, 22, 80, 90, 18, 2, 6]

private theorem bfs1780 : bfsCheck 15 (adjData adj1780) (witnessData witness1780) = true := Eq.refl true

private theorem scores1780 : scoresCheck 15 2 (witnessData witness1780) scaled1780.toList = true := Eq.refl true

private theorem margin1780 : marginCheck 15 (adjData adj1780) scaled1780.toList = true := Eq.refl true

private def vertices1780 : Vector code1780.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1780.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1780.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1780.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1780.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1780.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1780.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1780.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1780.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1780.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1780.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1780.extra 4))⟩]

private def edges1780 : List (code1780.Vertex × code1780.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1780.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1780.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1780.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1780.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1780.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1780.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1780.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1780.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1780.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1780.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1780.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1780.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1780.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1780.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1780.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1780.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1780.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1780.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1780.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1780.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1780.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1780.extra 4))⟩, Sum.inl 3)]

private theorem increasing1780 : MostafaCompact.increasing (vertices1780.toList.map (vertexKey code1780)) = true := Eq.refl true

private theorem verticesChecked1780 : (letI := codeOrder code1780; vertexVector code1780.Vertex) = vertices1780 :=
  vertexVector_of_increasing code1780 vertices1780 increasing1780

private theorem edgesChecked1780 : ((orderedEdges code1780) == edges1780) = true := Eq.refl true

private theorem adjRaw1780 : ((predecessorsFrom code1780 vertices1780 edges1780).toList == adj1780.toList) = true := Eq.refl true

private theorem adjChecked1780 : (letI := codeOrder code1780; indexedPredecessors code1780.graph) = adj1780 := by
  rw [← predecessorsFrom_eq, verticesChecked1780, beq_iff_eq.mp edgesChecked1780]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1780)

private theorem serial1780 : serialCode code1780 = [21, 289, 306, 560, 563] := Eq.refl [21, 289, 306, 560, 563]

private theorem decoded1780 : decodeKey 4 [21, 289, 306, 560, 563] = some code1780 := by
  rw [← serial1780]
  exact decodeKey_serial code1780 (by decide) (by decide +kernel)

private def code1781 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 2, 1, 2].get⟩

private def adj1781 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 12], [1, 7], [5, 11, 13], [2, 4], [9, 11, 14], [3, 10], [2, 9], [6, 8], [7, 12], [4, 6], [2, 10], [4, 14], [6, 13]]

private def witness1781 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (9, 1), (3, 1), (7, 1), (8, 1), (4, 1), (9, 1), (5, 1), (9, 1), (10, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (8, 1), (2, 1), (6, 1), (7, 1), (3, 1), (8, 1), (4, 1), (8, 1), (9, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (7, 1), (1, 1), (5, 1), (6, 1), (2, 1), (7, 1), (3, 1), (7, 1), (8, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (0, 1), (6, 1), (2, 1), (1, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (0, 1), (4, 1), (5, 1), (1, 1), (6, 1), (2, 1), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (3, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (0, 1), (5, 1), (1, 1), (5, 1), (6, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (1, 1), (6, 1), (3, 1), (2, 1), (5, 1), (0, 1), (4, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (4, 1), (0, 1), (4, 1), (5, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (2, 1), (6, 1), (4, 2), (3, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (2, 1), (3, 1), (1, 1), (7, 2), (3, 1), (2, 1), (6, 2), (2, 1), (5, 2), (1, 1), (0, 1)]]

private def scaled1781 : Vector Nat 15 := #v[0, 26, 103, 48, 46, 52, 22, 66, 37, 28, 80, 6, 90, 11, 5]

private theorem bfs1781 : bfsCheck 15 (adjData adj1781) (witnessData witness1781) = true := Eq.refl true

private theorem scores1781 : scoresCheck 15 2 (witnessData witness1781) scaled1781.toList = true := Eq.refl true

private theorem margin1781 : marginCheck 15 (adjData adj1781) scaled1781.toList = true := Eq.refl true

private def vertices1781 : Vector code1781.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1781.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1781.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1781.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1781.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1781.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1781.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1781.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1781.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1781.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1781.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1781.extra 4))⟩]

private def edges1781 : List (code1781.Vertex × code1781.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1781.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1781.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1781.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1781.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1781.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1781.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1781.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1781.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1781.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1781.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1781.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1781.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1781.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1781.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1781.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1781.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1781.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1781.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1781.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1781.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1781.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1781.extra 4))⟩, Sum.inl 3)]

private theorem increasing1781 : MostafaCompact.increasing (vertices1781.toList.map (vertexKey code1781)) = true := Eq.refl true

private theorem verticesChecked1781 : (letI := codeOrder code1781; vertexVector code1781.Vertex) = vertices1781 :=
  vertexVector_of_increasing code1781 vertices1781 increasing1781

private theorem edgesChecked1781 : ((orderedEdges code1781) == edges1781) = true := Eq.refl true

private theorem adjRaw1781 : ((predecessorsFrom code1781 vertices1781 edges1781).toList == adj1781.toList) = true := Eq.refl true

private theorem adjChecked1781 : (letI := codeOrder code1781; indexedPredecessors code1781.graph) = adj1781 := by
  rw [← predecessorsFrom_eq, verticesChecked1781, beq_iff_eq.mp edgesChecked1781]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1781)

private theorem serial1781 : serialCode code1781 = [21, 289, 306, 561, 562] := Eq.refl [21, 289, 306, 561, 562]

private theorem decoded1781 : decodeKey 4 [21, 289, 306, 561, 562] = some code1781 := by
  rw [← serial1781]
  exact decodeKey_serial code1781 (by decide) (by decide +kernel)

private def code1782 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 3, 0, 2].get⟩

private def adj1782 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 12], [1, 7], [5, 6, 13], [2, 4], [4, 10, 14], [3, 11], [2, 9], [8, 10], [6, 9], [7, 12], [2, 11], [4, 14], [6, 13]]

private def witness1782 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (9, 1), (3, 1), (7, 1), (8, 1), (9, 1), (4, 1), (5, 1), (9, 1), (10, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (8, 1), (2, 1), (6, 1), (7, 1), (8, 1), (3, 1), (4, 1), (8, 1), (9, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (7, 1), (1, 1), (5, 1), (6, 1), (7, 1), (2, 1), (3, 1), (7, 1), (8, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (1, 1), (5, 1), (3, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (0, 1), (6, 1), (3, 1), (2, 1), (1, 1), (5, 1), (4, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (0, 1), (4, 1), (5, 1), (6, 1), (1, 1), (2, 1), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (3, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (2, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (4, 1), (5, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (2, 2), (6, 1), (4, 1), (4, 2), (3, 2), (5, 1), (4, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (2, 2), (3, 2), (1, 1), (7, 2), (4, 1), (3, 1), (2, 1), (6, 2), (5, 2), (1, 1), (0, 1)]]

private def scaled1782 : Vector Nat 15 := #v[0, 26, 104, 48, 55, 60, 25, 66, 30, 20, 12, 80, 90, 9, 3]

private theorem bfs1782 : bfsCheck 15 (adjData adj1782) (witnessData witness1782) = true := Eq.refl true

private theorem scores1782 : scoresCheck 15 2 (witnessData witness1782) scaled1782.toList = true := Eq.refl true

private theorem margin1782 : marginCheck 15 (adjData adj1782) scaled1782.toList = true := Eq.refl true

private def vertices1782 : Vector code1782.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1782.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1782.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1782.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1782.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1782.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1782.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1782.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1782.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1782.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1782.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1782.extra 4))⟩]

private def edges1782 : List (code1782.Vertex × code1782.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1782.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1782.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1782.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1782.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1782.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1782.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1782.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1782.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1782.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1782.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1782.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1782.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1782.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1782.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1782.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1782.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1782.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1782.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1782.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1782.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1782.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1782.extra 4))⟩, Sum.inl 3)]

private theorem increasing1782 : MostafaCompact.increasing (vertices1782.toList.map (vertexKey code1782)) = true := Eq.refl true

private theorem verticesChecked1782 : (letI := codeOrder code1782; vertexVector code1782.Vertex) = vertices1782 :=
  vertexVector_of_increasing code1782 vertices1782 increasing1782

private theorem edgesChecked1782 : ((orderedEdges code1782) == edges1782) = true := Eq.refl true

private theorem adjRaw1782 : ((predecessorsFrom code1782 vertices1782 edges1782).toList == adj1782.toList) = true := Eq.refl true

private theorem adjChecked1782 : (letI := codeOrder code1782; indexedPredecessors code1782.graph) = adj1782 := by
  rw [← predecessorsFrom_eq, verticesChecked1782, beq_iff_eq.mp edgesChecked1782]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1782)

private theorem serial1782 : serialCode code1782 = [21, 289, 307, 560, 562] := Eq.refl [21, 289, 307, 560, 562]

private theorem decoded1782 : decodeKey 4 [21, 289, 307, 560, 562] = some code1782 := by
  rw [← serial1782]
  exact decodeKey_serial code1782 (by decide) (by decide +kernel)

private def code1783 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 3, 1, 1].get⟩

private def adj1783 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 13], [1, 7], [5, 12, 14], [2, 4], [10, 12, 14], [3, 11], [2, 9], [8, 10], [6, 9], [7, 13], [4, 6], [2, 11], [4, 6]]

private def witness1783 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (10, 3), (3, 1), (7, 1), (8, 1), (9, 1), (4, 1), (9, 1), (5, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (9, 3), (2, 1), (6, 1), (7, 1), (8, 1), (3, 1), (8, 1), (4, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (4, 3), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (8, 3), (1, 1), (5, 1), (6, 1), (7, 1), (2, 1), (7, 1), (3, 1), (7, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 2), (5, 1), (3, 1), (4, 3), (3, 2), (4, 1), (1, 1), (3, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (3, 2), (4, 1), (2, 1), (3, 1), (4, 3), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(10, 3), (9, 3), (4, 3), (8, 3), (2, 2), (3, 2), (0, 1), (7, 3), (3, 1), (2, 1), (1, 1), (6, 3), (1, 1), (5, 3), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (7, 3), (0, 1), (4, 1), (5, 1), (6, 1), (1, 1), (6, 1), (2, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (4, 3), (3, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 2), (4, 3), (1, 1), (6, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (6, 3), (1, 1), (3, 1), (4, 1), (5, 1), (0, 1), (5, 1), (1, 1), (5, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (1, 1), (6, 1), (4, 2), (3, 1), (2, 1), (5, 1), (0, 1), (4, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 3), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (4, 1), (0, 1), (4, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (1, 1), (6, 1), (4, 2), (3, 1), (2, 1), (5, 1), (2, 2), (4, 1), (0, 1)]]

private def scaled1783 : Vector Nat 15 := #v[0, 78, 316, 144, 143, 168, 47, 198, 108, 76, 48, 240, 27, 270, 27]

private theorem bfs1783 : bfsCheck 15 (adjData adj1783) (witnessData witness1783) = true := Eq.refl true

private theorem scores1783 : scoresCheck 15 6 (witnessData witness1783) scaled1783.toList = true := Eq.refl true

private theorem margin1783 : marginCheck 15 (adjData adj1783) scaled1783.toList = true := Eq.refl true

private def vertices1783 : Vector code1783.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1783.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1783.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1783.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1783.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1783.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1783.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1783.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1783.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1783.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1783.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1783.extra 4))⟩]

private def edges1783 : List (code1783.Vertex × code1783.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1783.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1783.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1783.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1783.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1783.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1783.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1783.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1783.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1783.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1783.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1783.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1783.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1783.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1783.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1783.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1783.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1783.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1783.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1783.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1783.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1783.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1783.extra 4))⟩, Sum.inl 3)]

private theorem increasing1783 : MostafaCompact.increasing (vertices1783.toList.map (vertexKey code1783)) = true := Eq.refl true

private theorem verticesChecked1783 : (letI := codeOrder code1783; vertexVector code1783.Vertex) = vertices1783 :=
  vertexVector_of_increasing code1783 vertices1783 increasing1783

private theorem edgesChecked1783 : ((orderedEdges code1783) == edges1783) = true := Eq.refl true

private theorem adjRaw1783 : ((predecessorsFrom code1783 vertices1783 edges1783).toList == adj1783.toList) = true := Eq.refl true

private theorem adjChecked1783 : (letI := codeOrder code1783; indexedPredecessors code1783.graph) = adj1783 := by
  rw [← predecessorsFrom_eq, verticesChecked1783, beq_iff_eq.mp edgesChecked1783]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1783)

private theorem serial1783 : serialCode code1783 = [21, 289, 307, 561, 561] := Eq.refl [21, 289, 307, 561, 561]

private theorem decoded1783 : decodeKey 4 [21, 289, 307, 561, 561] = some code1783 := by
  rw [← serial1783]
  exact decodeKey_serial code1783 (by decide) (by decide +kernel)

private def code1784 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 2, 2, 0, 2].get⟩

private def adj1784 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 9, 12], [1, 8], [6, 7, 13], [2, 7], [4, 10, 14], [4, 5], [3, 11], [2, 10], [6, 9], [8, 12], [2, 11], [4, 14], [6, 13]]

private def witness1784 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (9, 1), (7, 1), (9, 1), (8, 1), (3, 1), (7, 1), (8, 1), (4, 1), (5, 1), (10, 1), (10, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (8, 1), (6, 1), (8, 1), (7, 1), (2, 1), (6, 1), (7, 1), (3, 1), (4, 1), (9, 1), (9, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (7, 1), (5, 1), (7, 1), (6, 1), (1, 1), (5, 1), (6, 1), (2, 1), (3, 1), (8, 1), (8, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (0, 1), (2, 1), (1, 1), (1, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (2, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (3, 1), (0, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (2, 2), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (6, 1), (4, 1), (6, 1), (5, 1), (0, 1), (4, 1), (5, 1), (1, 1), (2, 1), (7, 1), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (3, 1), (1, 1), (3, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (0, 1), (1, 1), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (5, 1), (5, 1)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (1, 1), (3, 1), (2, 2), (2, 1), (7, 1), (4, 2), (3, 2), (6, 1), (5, 1), (0, 1), (1, 1)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (2, 2), (4, 2), (1, 1), (3, 2), (7, 1), (3, 1), (2, 1), (6, 1), (5, 1), (1, 1), (0, 1)]]

private def scaled1784 : Vector Nat 15 := #v[0, 26, 102, 48, 31, 44, 31, 36, 66, 44, 36, 80, 90, 3, 3]

private theorem bfs1784 : bfsCheck 15 (adjData adj1784) (witnessData witness1784) = true := Eq.refl true

private theorem scores1784 : scoresCheck 15 2 (witnessData witness1784) scaled1784.toList = true := Eq.refl true

private theorem margin1784 : marginCheck 15 (adjData adj1784) scaled1784.toList = true := Eq.refl true

private def vertices1784 : Vector code1784.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1784.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1784.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1784.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1784.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1784.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1784.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1784.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1784.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1784.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1784.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1784.extra 4))⟩]

private def edges1784 : List (code1784.Vertex × code1784.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1784.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1784.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1784.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1784.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1784.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1784.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1784.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1784.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1784.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1784.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1784.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1784.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1784.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1784.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1784.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1784.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1784.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1784.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1784.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1784.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1784.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1784.extra 4))⟩, Sum.inl 3)]

private theorem increasing1784 : MostafaCompact.increasing (vertices1784.toList.map (vertexKey code1784)) = true := Eq.refl true

private theorem verticesChecked1784 : (letI := codeOrder code1784; vertexVector code1784.Vertex) = vertices1784 :=
  vertexVector_of_increasing code1784 vertices1784 increasing1784

private theorem edgesChecked1784 : ((orderedEdges code1784) == edges1784) = true := Eq.refl true

private theorem adjRaw1784 : ((predecessorsFrom code1784 vertices1784 edges1784).toList == adj1784.toList) = true := Eq.refl true

private theorem adjChecked1784 : (letI := codeOrder code1784; indexedPredecessors code1784.graph) = adj1784 := by
  rw [← predecessorsFrom_eq, verticesChecked1784, beq_iff_eq.mp edgesChecked1784]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1784)

private theorem serial1784 : serialCode code1784 = [21, 290, 306, 560, 562] := Eq.refl [21, 290, 306, 560, 562]

private theorem decoded1784 : decodeKey 4 [21, 290, 306, 560, 562] = some code1784 := by
  rw [← serial1784]
  exact decodeKey_serial code1784 (by decide) (by decide +kernel)

private def code1785 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 2, 2, 1, 1].get⟩

private def adj1785 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 9, 13], [1, 8], [7, 12, 14], [2, 7], [10, 12, 14], [4, 5], [3, 11], [2, 10], [6, 9], [8, 13], [4, 6], [2, 11], [4, 6]]

private def witness1785 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (9, 1), (7, 1), (9, 1), (8, 1), (3, 1), (7, 1), (8, 1), (4, 1), (10, 2), (5, 1), (10, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (8, 1), (6, 1), (8, 1), (7, 1), (2, 1), (6, 1), (7, 1), (3, 1), (9, 2), (4, 1), (9, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (1, 1), (4, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (7, 1), (5, 1), (7, 1), (6, 1), (1, 1), (5, 1), (6, 1), (2, 1), (8, 2), (3, 1), (8, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (0, 1), (2, 1), (2, 2), (1, 1), (6, 1), (4, 3), (3, 2), (5, 1), (1, 1), (4, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (0, 1), (4, 3), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 2), (4, 3), (0, 1), (3, 2), (6, 1), (2, 1), (1, 1), (5, 1), (1, 1), (4, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (3, 2), (0, 1), (5, 1), (3, 1), (4, 3), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (6, 1), (4, 1), (6, 1), (5, 1), (0, 1), (4, 1), (5, 1), (1, 1), (7, 2), (2, 1), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (4, 3), (2, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (3, 1), (1, 1), (4, 3), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (0, 1), (6, 2), (1, 1), (6, 2)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (1, 1), (3, 1), (1, 1), (2, 1), (7, 2), (3, 1), (2, 1), (6, 2), (0, 1), (5, 2), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (5, 2), (0, 1), (5, 2)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (1, 1), (3, 1), (1, 1), (2, 1), (7, 2), (3, 1), (2, 1), (6, 2), (2, 2), (5, 2), (0, 1)]]

private def scaled1785 : Vector Nat 15 := #v[0, 78, 312, 144, 83, 136, 83, 108, 198, 136, 108, 240, 15, 270, 15]

private theorem bfs1785 : bfsCheck 15 (adjData adj1785) (witnessData witness1785) = true := Eq.refl true

private theorem scores1785 : scoresCheck 15 6 (witnessData witness1785) scaled1785.toList = true := Eq.refl true

private theorem margin1785 : marginCheck 15 (adjData adj1785) scaled1785.toList = true := Eq.refl true

private def vertices1785 : Vector code1785.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1785.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1785.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1785.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1785.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1785.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1785.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1785.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1785.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1785.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1785.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1785.extra 4))⟩]

private def edges1785 : List (code1785.Vertex × code1785.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1785.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1785.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1785.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1785.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1785.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1785.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1785.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1785.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1785.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1785.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1785.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1785.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1785.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1785.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1785.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1785.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1785.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1785.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1785.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1785.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1785.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1785.extra 4))⟩, Sum.inl 3)]

private theorem increasing1785 : MostafaCompact.increasing (vertices1785.toList.map (vertexKey code1785)) = true := Eq.refl true

private theorem verticesChecked1785 : (letI := codeOrder code1785; vertexVector code1785.Vertex) = vertices1785 :=
  vertexVector_of_increasing code1785 vertices1785 increasing1785

private theorem edgesChecked1785 : ((orderedEdges code1785) == edges1785) = true := Eq.refl true

private theorem adjRaw1785 : ((predecessorsFrom code1785 vertices1785 edges1785).toList == adj1785.toList) = true := Eq.refl true

private theorem adjChecked1785 : (letI := codeOrder code1785; indexedPredecessors code1785.graph) = adj1785 := by
  rw [← predecessorsFrom_eq, verticesChecked1785, beq_iff_eq.mp edgesChecked1785]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1785)

private theorem serial1785 : serialCode code1785 = [21, 290, 306, 561, 561] := Eq.refl [21, 290, 306, 561, 561]

private theorem decoded1785 : decodeKey 4 [21, 290, 306, 561, 561] = some code1785 := by
  rw [← serial1785]
  exact decodeKey_serial code1785 (by decide) (by decide +kernel)

private def code1786 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 0, 5].get⟩

private def adj1786 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 14], [1, 6], [2, 5, 9], [2, 4, 13], [3, 7], [6, 8], [7, 14], [4, 10], [9, 11], [10, 12], [11, 13], [5, 12], [2, 8]]

private def witness1786 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (5, 1), (9, 1), (10, 1), (11, 2), (10, 1), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (4, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (3, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (3, 1), (7, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(11, 2), (10, 2), (4, 2), (9, 2), (3, 1), (3, 1), (8, 2), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (3, 1), (2, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (1, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1)]]

private def scaled1786 : Vector Nat 15 := #v[0, 26, 98, 48, 46, 46, 66, 80, 90, 30, 14, 6, 14, 30, 96]

private theorem bfs1786 : bfsCheck 15 (adjData adj1786) (witnessData witness1786) = true := Eq.refl true

private theorem scores1786 : scoresCheck 15 2 (witnessData witness1786) scaled1786.toList = true := Eq.refl true

private theorem margin1786 : marginCheck 15 (adjData adj1786) scaled1786.toList = true := Eq.refl true

private def vertices1786 : Vector code1786.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1786.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1786.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1786.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1786.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1786.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1786.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1786.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1786.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1786.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1786.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1786.extra 0))⟩]

private def edges1786 : List (code1786.Vertex × code1786.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1786.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1786.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1786.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1786.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1786.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1786.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1786.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1786.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1786.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1786.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1786.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1786.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1786.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1786.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1786.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1786.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1786.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1786.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1786.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1786.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1786.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1786.extra 4))⟩, Sum.inl 3)]

private theorem increasing1786 : MostafaCompact.increasing (vertices1786.toList.map (vertexKey code1786)) = true := Eq.refl true

private theorem verticesChecked1786 : (letI := codeOrder code1786; vertexVector code1786.Vertex) = vertices1786 :=
  vertexVector_of_increasing code1786 vertices1786 increasing1786

private theorem edgesChecked1786 : ((orderedEdges code1786) == edges1786) = true := Eq.refl true

private theorem adjRaw1786 : ((predecessorsFrom code1786 vertices1786 edges1786).toList == adj1786.toList) = true := Eq.refl true

private theorem adjChecked1786 : (letI := codeOrder code1786; indexedPredecessors code1786.graph) = adj1786 := by
  rw [← predecessorsFrom_eq, verticesChecked1786, beq_iff_eq.mp edgesChecked1786]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1786)

private theorem serial1786 : serialCode code1786 = [22, 288, 304, 560, 565] := Eq.refl [22, 288, 304, 560, 565]

private theorem decoded1786 : decodeKey 4 [22, 288, 304, 560, 565] = some code1786 := by
  rw [← serial1786]
  exact decodeKey_serial code1786 (by decide) (by decide +kernel)

private def code1787 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 1, 4].get⟩

private def adj1787 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 14], [1, 6], [2, 8, 10], [2, 8, 13], [3, 7], [6, 9], [4, 5], [7, 14], [4, 11], [10, 12], [11, 13], [5, 12], [2, 9]]

private def witness1787 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (9, 2), (5, 1), (9, 1), (10, 1), (10, 1), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (8, 2), (4, 1), (8, 1), (9, 1), (9, 1), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (7, 2), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 2), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 2), (0, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (3, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (6, 2), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (5, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (1, 1), (6, 2), (5, 2), (0, 1), (4, 2), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 2), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (3, 2), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (3, 1), (7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (3, 1), (2, 1), (7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (3, 2), (1, 1), (6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1)]]

private def scaled1787 : Vector Nat 15 := #v[0, 26, 101, 48, 46, 46, 66, 80, 3, 90, 22, 6, 6, 22, 96]

private theorem bfs1787 : bfsCheck 15 (adjData adj1787) (witnessData witness1787) = true := Eq.refl true

private theorem scores1787 : scoresCheck 15 2 (witnessData witness1787) scaled1787.toList = true := Eq.refl true

private theorem margin1787 : marginCheck 15 (adjData adj1787) scaled1787.toList = true := Eq.refl true

private def vertices1787 : Vector code1787.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1787.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1787.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1787.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1787.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1787.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1787.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1787.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1787.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1787.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1787.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1787.extra 0))⟩]

private def edges1787 : List (code1787.Vertex × code1787.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1787.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1787.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1787.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1787.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1787.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1787.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1787.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1787.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1787.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1787.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1787.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1787.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1787.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1787.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1787.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1787.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1787.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1787.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1787.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1787.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1787.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1787.extra 4))⟩, Sum.inl 3)]

private theorem increasing1787 : MostafaCompact.increasing (vertices1787.toList.map (vertexKey code1787)) = true := Eq.refl true

private theorem verticesChecked1787 : (letI := codeOrder code1787; vertexVector code1787.Vertex) = vertices1787 :=
  vertexVector_of_increasing code1787 vertices1787 increasing1787

private theorem edgesChecked1787 : ((orderedEdges code1787) == edges1787) = true := Eq.refl true

private theorem adjRaw1787 : ((predecessorsFrom code1787 vertices1787 edges1787).toList == adj1787.toList) = true := Eq.refl true

private theorem adjChecked1787 : (letI := codeOrder code1787; indexedPredecessors code1787.graph) = adj1787 := by
  rw [← predecessorsFrom_eq, verticesChecked1787, beq_iff_eq.mp edgesChecked1787]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1787)

private theorem serial1787 : serialCode code1787 = [22, 288, 304, 561, 564] := Eq.refl [22, 288, 304, 561, 564]

private theorem decoded1787 : decodeKey 4 [22, 288, 304, 561, 564] = some code1787 := by
  rw [← serial1787]
  exact decodeKey_serial code1787 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1776).take 12 = [[21, 288, 308, 561, 561], [21, 289, 305, 560, 564], [21, 289, 305, 561, 563], [21, 289, 305, 562, 562], [21, 289, 306, 560, 563], [21, 289, 306, 561, 562], [21, 289, 307, 560, 562], [21, 289, 307, 561, 561], [21, 290, 306, 560, 562], [21, 290, 306, 561, 561], [22, 288, 304, 560, 565], [22, 288, 304, 561, 564]] :=
  Eq.refl [[21, 288, 308, 561, 561], [21, 289, 305, 560, 564], [21, 289, 305, 561, 563], [21, 289, 305, 562, 562], [21, 289, 306, 560, 563], [21, 289, 306, 561, 562], [21, 289, 307, 560, 562], [21, 289, 307, 561, 561], [21, 290, 306, 560, 562], [21, 290, 306, 561, 561], [22, 288, 304, 560, 565], [22, 288, 304, 561, 564]]

theorem slice1776 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1776 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1776 (MostafaFinal.strict_of_compact code1776 adj1776 witness1776
    scaled1776 6 adjChecked1776.symm bfs1776 scores1776 margin1776)
  (scoresOn_cons decoded1777 (MostafaFinal.strict_of_compact code1777 adj1777 witness1777
    scaled1777 2 adjChecked1777.symm bfs1777 scores1777 margin1777)
  (scoresOn_cons decoded1778 (MostafaFinal.strict_of_compact code1778 adj1778 witness1778
    scaled1778 6 adjChecked1778.symm bfs1778 scores1778 margin1778)
  (scoresOn_cons decoded1779 (MostafaFinal.strict_of_compact code1779 adj1779 witness1779
    scaled1779 2 adjChecked1779.symm bfs1779 scores1779 margin1779)
  (scoresOn_cons decoded1780 (MostafaFinal.strict_of_compact code1780 adj1780 witness1780
    scaled1780 2 adjChecked1780.symm bfs1780 scores1780 margin1780)
  (scoresOn_cons decoded1781 (MostafaFinal.strict_of_compact code1781 adj1781 witness1781
    scaled1781 2 adjChecked1781.symm bfs1781 scores1781 margin1781)
  (scoresOn_cons decoded1782 (MostafaFinal.strict_of_compact code1782 adj1782 witness1782
    scaled1782 2 adjChecked1782.symm bfs1782 scores1782 margin1782)
  (scoresOn_cons decoded1783 (MostafaFinal.strict_of_compact code1783 adj1783 witness1783
    scaled1783 6 adjChecked1783.symm bfs1783 scores1783 margin1783)
  (scoresOn_cons decoded1784 (MostafaFinal.strict_of_compact code1784 adj1784 witness1784
    scaled1784 2 adjChecked1784.symm bfs1784 scores1784 margin1784)
  (scoresOn_cons decoded1785 (MostafaFinal.strict_of_compact code1785 adj1785 witness1785
    scaled1785 6 adjChecked1785.symm bfs1785 scores1785 margin1785)
  (scoresOn_cons decoded1786 (MostafaFinal.strict_of_compact code1786 adj1786 witness1786
    scaled1786 2 adjChecked1786.symm bfs1786 scores1786 margin1786)
  (scoresOn_cons decoded1787 (MostafaFinal.strict_of_compact code1787 adj1787 witness1787
    scaled1787 2 adjChecked1787.symm bfs1787 scores1787 margin1787)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1776N12
