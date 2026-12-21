/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1812N3
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1812 through 1814. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1812N3

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1812 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[8, 0, 1, 1, 1].get⟩

private def adj1812 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 9, 11], [7, 9, 11], [3, 8], [2, 5], [6, 10], [4, 5], [8, 12], [4, 5], [10, 13], [12, 14], [2, 13]]

private def witness1812 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (9, 1), (2, 1), (10, 1), (11, 1), (3, 1), (10, 1), (4, 1), (11, 1), (5, 1), (11, 1), (6, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (8, 1), (1, 1), (9, 1), (10, 1), (2, 1), (9, 1), (3, 1), (10, 1), (4, 1), (10, 1), (5, 1), (6, 1), (7, 1)], #v[(9, 1), (8, 1), (0, 1), (7, 1), (1, 1), (2, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (7, 1), (0, 1), (8, 1), (9, 1), (1, 1), (8, 1), (2, 1), (9, 1), (3, 1), (9, 1), (4, 1), (5, 1), (6, 1)], #v[(10, 1), (9, 1), (1, 1), (8, 1), (0, 1), (2, 2), (7, 1), (2, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1)], #v[(11, 1), (10, 1), (2, 1), (9, 1), (2, 2), (0, 1), (8, 1), (1, 1), (7, 1), (1, 1), (6, 1), (1, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (6, 1), (1, 1), (7, 1), (8, 1), (0, 1), (7, 1), (1, 1), (8, 1), (2, 1), (8, 1), (3, 1), (4, 1), (5, 1)], #v[(10, 1), (9, 1), (1, 1), (8, 1), (2, 1), (1, 1), (7, 1), (0, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (5, 1), (2, 1), (6, 1), (7, 1), (1, 1), (6, 1), (0, 1), (7, 1), (1, 1), (7, 1), (2, 1), (3, 1), (4, 1)], #v[(11, 1), (10, 1), (2, 1), (9, 1), (1, 1), (1, 1), (8, 1), (2, 1), (7, 1), (0, 1), (6, 1), (2, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 1), (2, 1), (5, 1), (1, 1), (6, 1), (0, 1), (6, 1), (1, 1), (2, 1), (3, 1)], #v[(11, 1), (10, 1), (2, 1), (9, 1), (1, 1), (1, 1), (8, 1), (2, 1), (7, 1), (2, 2), (6, 1), (0, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (1, 1), (5, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (3, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1812 : Vector Nat 15 := #v[0, 26, 92, 48, 41, 5, 66, 20, 80, 1, 90, 1, 96, 98, 96]

private theorem bfs1812 : bfsCheck 15 (adjData adj1812) (witnessData witness1812) = true := Eq.refl true

private theorem scores1812 : scoresCheck 15 2 (witnessData witness1812) scaled1812.toList = true := Eq.refl true

private theorem margin1812 : marginCheck 15 (adjData adj1812) scaled1812.toList = true := Eq.refl true

private def vertices1812 : Vector code1812.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1812.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1812.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1812.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1812.extra 0))⟩]

private def edges1812 : List (code1812.Vertex × code1812.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1812.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1812.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1812.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1812.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1812.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1812.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1812.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1812.extra 0))⟩), (Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1812.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1812.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1812.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1812.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1812.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1812.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1812.extra 4))⟩, Sum.inl 3)]

private theorem increasing1812 : MostafaCompact.increasing (vertices1812.toList.map (vertexKey code1812)) = true := Eq.refl true

private theorem verticesChecked1812 : (letI := codeOrder code1812; vertexVector code1812.Vertex) = vertices1812 :=
  vertexVector_of_increasing code1812 vertices1812 increasing1812

private theorem edgesChecked1812 : ((orderedEdges code1812) == edges1812) = true := Eq.refl true

private theorem adjRaw1812 : ((predecessorsFrom code1812 vertices1812 edges1812).toList == adj1812.toList) = true := Eq.refl true

private theorem adjChecked1812 : (letI := codeOrder code1812; indexedPredecessors code1812.graph) = adj1812 := by
  rw [← predecessorsFrom_eq, verticesChecked1812, beq_iff_eq.mp edgesChecked1812]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1812)

private theorem serial1812 : serialCode code1812 = [24, 288, 305, 561, 561] := Eq.refl [24, 288, 305, 561, 561]

private theorem decoded1812 : decodeKey 4 [24, 288, 305, 561, 561] = some code1812 := by
  rw [← serial1812]
  exact decodeKey_serial code1812 (by decide) (by decide +kernel)

private def code1813 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[9, 0, 0, 0, 2].get⟩

private def adj1813 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 14], [1, 6], [2, 5, 9], [2, 4, 10], [3, 7], [6, 8], [7, 11], [4, 10], [5, 9], [8, 12], [11, 13], [12, 14], [2, 13]]

private def witness1813 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (10, 1), (2, 1), (11, 1), (11, 1), (3, 1), (4, 1), (5, 1), (12, 1), (12, 1), (6, 1), (7, 1), (8, 1), (9, 1)], #v[(1, 1), (0, 1), (9, 1), (1, 1), (10, 1), (10, 1), (2, 1), (3, 1), (4, 1), (11, 1), (11, 1), (5, 1), (6, 1), (7, 1), (8, 1)], #v[(10, 1), (9, 1), (0, 1), (8, 1), (1, 1), (1, 1), (7, 1), (6, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (8, 1), (0, 1), (9, 1), (9, 1), (1, 1), (2, 1), (3, 1), (10, 1), (10, 1), (4, 1), (5, 1), (6, 1), (7, 1)], #v[(11, 1), (10, 1), (1, 1), (9, 1), (0, 1), (1, 1), (8, 1), (7, 1), (6, 1), (1, 1), (2, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(11, 1), (10, 1), (1, 1), (9, 1), (1, 1), (0, 1), (8, 1), (7, 1), (6, 1), (2, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (7, 1), (1, 1), (8, 1), (8, 1), (0, 1), (1, 1), (2, 1), (9, 1), (9, 1), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (6, 1), (2, 1), (7, 1), (7, 1), (1, 1), (0, 1), (1, 1), (8, 1), (8, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (6, 1), (2, 1), (1, 1), (0, 1), (7, 1), (7, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(12, 1), (11, 1), (2, 1), (10, 1), (1, 1), (2, 2), (9, 1), (8, 1), (7, 1), (0, 1), (1, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(12, 1), (11, 1), (2, 1), (10, 1), (2, 2), (1, 1), (9, 1), (8, 1), (7, 1), (1, 1), (0, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (6, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 1), (2, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1813 : Vector Nat 15 := #v[0, 26, 80, 48, 23, 23, 66, 80, 90, 1, 1, 96, 98, 96, 90]

private theorem bfs1813 : bfsCheck 15 (adjData adj1813) (witnessData witness1813) = true := Eq.refl true

private theorem scores1813 : scoresCheck 15 2 (witnessData witness1813) scaled1813.toList = true := Eq.refl true

private theorem margin1813 : marginCheck 15 (adjData adj1813) scaled1813.toList = true := Eq.refl true

private def vertices1813 : Vector code1813.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1813.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1813.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨8, by decide⟩ : Fin (code1813.extra 0))⟩]

private def edges1813 : List (code1813.Vertex × code1813.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1813.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1813.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1813.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1813.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1813.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1813.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1813.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1813.extra 0))⟩), (Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inr ⟨0, (⟨8, by decide⟩ : Fin (code1813.extra 0))⟩), (Sum.inr ⟨0, (⟨8, by decide⟩ : Fin (code1813.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1813.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1813.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1813.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1813.extra 4))⟩, Sum.inl 3)]

private theorem increasing1813 : MostafaCompact.increasing (vertices1813.toList.map (vertexKey code1813)) = true := Eq.refl true

private theorem verticesChecked1813 : (letI := codeOrder code1813; vertexVector code1813.Vertex) = vertices1813 :=
  vertexVector_of_increasing code1813 vertices1813 increasing1813

private theorem edgesChecked1813 : ((orderedEdges code1813) == edges1813) = true := Eq.refl true

private theorem adjRaw1813 : ((predecessorsFrom code1813 vertices1813 edges1813).toList == adj1813.toList) = true := Eq.refl true

private theorem adjChecked1813 : (letI := codeOrder code1813; indexedPredecessors code1813.graph) = adj1813 := by
  rw [← predecessorsFrom_eq, verticesChecked1813, beq_iff_eq.mp edgesChecked1813]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1813)

private theorem serial1813 : serialCode code1813 = [25, 288, 304, 560, 562] := Eq.refl [25, 288, 304, 560, 562]

private theorem decoded1813 : decodeKey 4 [25, 288, 304, 560, 562] = some code1813 := by
  rw [← serial1813]
  exact decodeKey_serial code1813 (by decide) (by decide +kernel)

private def code1814 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[9, 0, 0, 1, 1].get⟩

private def adj1814 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 14], [1, 6], [2, 8, 10], [2, 8, 10], [3, 7], [6, 9], [4, 5], [7, 11], [4, 5], [9, 12], [11, 13], [12, 14], [2, 13]]

private def witness1814 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (10, 1), (2, 1), (11, 1), (11, 1), (3, 1), (4, 1), (12, 2), (5, 1), (12, 2), (6, 1), (7, 1), (8, 1), (9, 1)], #v[(1, 1), (0, 1), (9, 1), (1, 1), (10, 1), (10, 1), (2, 1), (3, 1), (11, 2), (4, 1), (11, 2), (5, 1), (6, 1), (7, 1), (8, 1)], #v[(10, 1), (9, 1), (0, 1), (8, 1), (1, 1), (1, 1), (7, 1), (6, 1), (2, 2), (5, 1), (2, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (8, 1), (0, 1), (9, 1), (9, 1), (1, 1), (2, 1), (10, 2), (3, 1), (10, 2), (4, 1), (5, 1), (6, 1), (7, 1)], #v[(11, 1), (10, 1), (1, 1), (9, 1), (0, 1), (2, 3), (8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(11, 1), (10, 1), (1, 1), (9, 1), (2, 3), (0, 1), (8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (7, 1), (1, 1), (8, 1), (8, 1), (0, 1), (1, 1), (9, 2), (2, 1), (9, 2), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (6, 1), (2, 1), (7, 1), (7, 1), (1, 1), (0, 1), (8, 2), (1, 1), (8, 2), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(12, 2), (11, 2), (2, 2), (10, 2), (1, 1), (1, 1), (9, 2), (8, 2), (0, 1), (7, 2), (2, 2), (6, 2), (5, 2), (4, 2), (3, 2)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (6, 1), (2, 1), (1, 1), (7, 2), (0, 1), (7, 2), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(12, 2), (11, 2), (2, 2), (10, 2), (1, 1), (1, 1), (9, 2), (8, 2), (2, 2), (7, 2), (0, 1), (6, 2), (5, 2), (4, 2), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (6, 2), (1, 1), (6, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (3, 1), (5, 2), (2, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (3, 1), (5, 1), (4, 1), (4, 2), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 1), (2, 1), (6, 1), (5, 1), (3, 2), (4, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1814 : Vector Nat 15 := #v[0, 78, 242, 144, 69, 69, 198, 240, 2, 270, 2, 288, 294, 288, 270]

private theorem bfs1814 : bfsCheck 15 (adjData adj1814) (witnessData witness1814) = true := Eq.refl true

private theorem scores1814 : scoresCheck 15 6 (witnessData witness1814) scaled1814.toList = true := Eq.refl true

private theorem margin1814 : marginCheck 15 (adjData adj1814) scaled1814.toList = true := Eq.refl true

private def vertices1814 : Vector code1814.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1814.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1814.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨0, (⟨8, by decide⟩ : Fin (code1814.extra 0))⟩]

private def edges1814 : List (code1814.Vertex × code1814.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1814.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1814.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1814.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1814.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1814.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1814.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1814.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1814.extra 0))⟩), (Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inr ⟨0, (⟨8, by decide⟩ : Fin (code1814.extra 0))⟩), (Sum.inr ⟨0, (⟨8, by decide⟩ : Fin (code1814.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1814.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1814.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1814.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1814.extra 4))⟩, Sum.inl 3)]

private theorem increasing1814 : MostafaCompact.increasing (vertices1814.toList.map (vertexKey code1814)) = true := Eq.refl true

private theorem verticesChecked1814 : (letI := codeOrder code1814; vertexVector code1814.Vertex) = vertices1814 :=
  vertexVector_of_increasing code1814 vertices1814 increasing1814

private theorem edgesChecked1814 : ((orderedEdges code1814) == edges1814) = true := Eq.refl true

private theorem adjRaw1814 : ((predecessorsFrom code1814 vertices1814 edges1814).toList == adj1814.toList) = true := Eq.refl true

private theorem adjChecked1814 : (letI := codeOrder code1814; indexedPredecessors code1814.graph) = adj1814 := by
  rw [← predecessorsFrom_eq, verticesChecked1814, beq_iff_eq.mp edgesChecked1814]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1814)

private theorem serial1814 : serialCode code1814 = [25, 288, 304, 561, 561] := Eq.refl [25, 288, 304, 561, 561]

private theorem decoded1814 : decodeKey 4 [25, 288, 304, 561, 561] = some code1814 := by
  rw [← serial1814]
  exact decodeKey_serial code1814 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1812).take 3 = [[24, 288, 305, 561, 561], [25, 288, 304, 560, 562], [25, 288, 304, 561, 561]] :=
  Eq.refl [[24, 288, 305, 561, 561], [25, 288, 304, 560, 562], [25, 288, 304, 561, 561]]

theorem slice1812 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1812 3 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1812 (MostafaFinal.strict_of_compact code1812 adj1812 witness1812
    scaled1812 2 adjChecked1812.symm bfs1812 scores1812 margin1812)
  (scoresOn_cons decoded1813 (MostafaFinal.strict_of_compact code1813 adj1813 witness1813
    scaled1813 2 adjChecked1813.symm bfs1813 scores1813 margin1813)
  (scoresOn_cons decoded1814 (MostafaFinal.strict_of_compact code1814 adj1814 witness1814
    scaled1814 6 adjChecked1814.symm bfs1814 scores1814 margin1814)
  (scoresOn_nil 4))))

end Orbit4At1812N3
