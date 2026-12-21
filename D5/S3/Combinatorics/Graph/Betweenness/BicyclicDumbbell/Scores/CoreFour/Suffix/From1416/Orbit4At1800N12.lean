/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1800N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1800 through 1811. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1800N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1800 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 0, 0, 4].get⟩

private def adj1800 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 14], [1, 6], [2, 5, 9], [2, 4, 12], [3, 7], [6, 8], [7, 13], [4, 10], [9, 11], [10, 12], [5, 11], [8, 14], [2, 13]]

private def witness1800 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (9, 1), (3, 1), (4, 1), (5, 1), (10, 1), (11, 1), (11, 1), (10, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (8, 1), (2, 1), (3, 1), (4, 1), (9, 1), (10, 1), (10, 1), (9, 1), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (7, 1), (1, 1), (2, 1), (3, 1), (8, 1), (9, 1), (9, 1), (8, 1), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (1, 1), (6, 1), (5, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (1, 1), (0, 1), (6, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (6, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (2, 1), (7, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (3, 1)], #v[(11, 1), (10, 1), (3, 1), (9, 1), (2, 1), (3, 2), (8, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (4, 1)], #v[(11, 1), (10, 1), (3, 1), (9, 1), (3, 2), (2, 1), (8, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (2, 1), (1, 1), (7, 1), (6, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled1800 : Vector Nat 15 := #v[0, 26, 96, 48, 40, 40, 66, 80, 90, 22, 4, 4, 22, 96, 98]

private theorem bfs1800 : bfsCheck 15 (adjData adj1800) (witnessData witness1800) = true := Eq.refl true

private theorem scores1800 : scoresCheck 15 2 (witnessData witness1800) scaled1800.toList = true := Eq.refl true

private theorem margin1800 : marginCheck 15 (adjData adj1800) scaled1800.toList = true := Eq.refl true

private def vertices1800 : Vector code1800.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1800.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1800.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1800.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1800.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1800.extra 0))⟩]

private def edges1800 : List (code1800.Vertex × code1800.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1800.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1800.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1800.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1800.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1800.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1800.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1800.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1800.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1800.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1800.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1800.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1800.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1800.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1800.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1800.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1800.extra 4))⟩, Sum.inl 3)]

private theorem increasing1800 : MostafaCompact.increasing (vertices1800.toList.map (vertexKey code1800)) = true := Eq.refl true

private theorem verticesChecked1800 : (letI := codeOrder code1800; vertexVector code1800.Vertex) = vertices1800 :=
  vertexVector_of_increasing code1800 vertices1800 increasing1800

private theorem edgesChecked1800 : ((orderedEdges code1800) == edges1800) = true := Eq.refl true

private theorem adjRaw1800 : ((predecessorsFrom code1800 vertices1800 edges1800).toList == adj1800.toList) = true := Eq.refl true

private theorem adjChecked1800 : (letI := codeOrder code1800; indexedPredecessors code1800.graph) = adj1800 := by
  rw [← predecessorsFrom_eq, verticesChecked1800, beq_iff_eq.mp edgesChecked1800]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1800)

private theorem serial1800 : serialCode code1800 = [23, 288, 304, 560, 564] := Eq.refl [23, 288, 304, 560, 564]

private theorem decoded1800 : decodeKey 4 [23, 288, 304, 560, 564] = some code1800 := by
  rw [← serial1800]
  exact decodeKey_serial code1800 (by decide) (by decide +kernel)

private def code1801 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 0, 1, 3].get⟩

private def adj1801 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 14], [1, 6], [2, 8, 10], [2, 8, 12], [3, 7], [6, 9], [4, 5], [7, 13], [4, 11], [10, 12], [5, 11], [9, 14], [2, 13]]

private def witness1801 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (9, 1), (3, 1), (4, 1), (10, 2), (5, 1), (10, 1), (11, 2), (10, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (8, 1), (2, 1), (3, 1), (9, 2), (4, 1), (9, 1), (10, 2), (9, 1), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (1, 1), (5, 1), (4, 1), (2, 2), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (7, 1), (1, 1), (2, 1), (8, 2), (3, 1), (8, 1), (9, 2), (8, 1), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (2, 2), (6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 3), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 2), (0, 1), (6, 1), (5, 1), (1, 1), (4, 1), (3, 3), (2, 1), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (6, 1), (0, 1), (1, 1), (7, 2), (2, 1), (7, 1), (8, 2), (7, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (1, 1), (0, 1), (6, 2), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (2, 2), (8, 2), (1, 1), (1, 1), (7, 2), (6, 2), (0, 1), (5, 2), (2, 1), (3, 2), (2, 1), (4, 2), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (5, 2), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (3, 3), (7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1)], #v[(11, 2), (10, 2), (3, 2), (9, 2), (2, 1), (2, 1), (8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2), (4, 2)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (3, 3), (1, 1), (7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]

private def scaled1801 : Vector Nat 15 := #v[0, 78, 295, 144, 121, 121, 198, 240, 7, 270, 38, 10, 38, 288, 294]

private theorem bfs1801 : bfsCheck 15 (adjData adj1801) (witnessData witness1801) = true := Eq.refl true

private theorem scores1801 : scoresCheck 15 6 (witnessData witness1801) scaled1801.toList = true := Eq.refl true

private theorem margin1801 : marginCheck 15 (adjData adj1801) scaled1801.toList = true := Eq.refl true

private def vertices1801 : Vector code1801.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1801.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1801.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1801.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1801.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1801.extra 0))⟩]

private def edges1801 : List (code1801.Vertex × code1801.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1801.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1801.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1801.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1801.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1801.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1801.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1801.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1801.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1801.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1801.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1801.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1801.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1801.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1801.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1801.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1801.extra 4))⟩, Sum.inl 3)]

private theorem increasing1801 : MostafaCompact.increasing (vertices1801.toList.map (vertexKey code1801)) = true := Eq.refl true

private theorem verticesChecked1801 : (letI := codeOrder code1801; vertexVector code1801.Vertex) = vertices1801 :=
  vertexVector_of_increasing code1801 vertices1801 increasing1801

private theorem edgesChecked1801 : ((orderedEdges code1801) == edges1801) = true := Eq.refl true

private theorem adjRaw1801 : ((predecessorsFrom code1801 vertices1801 edges1801).toList == adj1801.toList) = true := Eq.refl true

private theorem adjChecked1801 : (letI := codeOrder code1801; indexedPredecessors code1801.graph) = adj1801 := by
  rw [← predecessorsFrom_eq, verticesChecked1801, beq_iff_eq.mp edgesChecked1801]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1801)

private theorem serial1801 : serialCode code1801 = [23, 288, 304, 561, 563] := Eq.refl [23, 288, 304, 561, 563]

private theorem decoded1801 : decodeKey 4 [23, 288, 304, 561, 563] = some code1801 := by
  rw [← serial1801]
  exact decodeKey_serial code1801 (by decide) (by decide +kernel)

private def code1802 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 0, 2, 2].get⟩

private def adj1802 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 14], [1, 6], [2, 8, 11], [2, 9, 12], [3, 7], [6, 10], [4, 9], [5, 8], [7, 13], [4, 12], [5, 11], [10, 14], [2, 13]]

private def witness1802 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (9, 1), (3, 1), (4, 1), (10, 1), (10, 1), (5, 1), (10, 1), (10, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (8, 1), (2, 1), (3, 1), (9, 1), (9, 1), (4, 1), (9, 1), (9, 1), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (7, 1), (1, 1), (2, 1), (8, 1), (8, 1), (3, 1), (8, 1), (8, 1), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (2, 1), (6, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 1), (0, 1), (6, 1), (5, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (6, 1), (0, 1), (1, 1), (7, 1), (7, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (1, 1), (0, 1), (6, 1), (6, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (2, 1), (7, 1), (6, 1), (0, 1), (1, 1), (5, 1), (2, 1), (3, 2), (4, 1), (3, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (2, 1), (1, 1), (7, 1), (6, 1), (1, 1), (0, 1), (5, 1), (3, 2), (2, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (5, 1), (5, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (2, 1), (7, 1), (6, 1), (2, 1), (3, 2), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (2, 1), (1, 1), (7, 1), (6, 1), (3, 2), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled1802 : Vector Nat 15 := #v[0, 26, 98, 48, 40, 40, 66, 80, 3, 3, 90, 3, 3, 96, 98]

private theorem bfs1802 : bfsCheck 15 (adjData adj1802) (witnessData witness1802) = true := Eq.refl true

private theorem scores1802 : scoresCheck 15 2 (witnessData witness1802) scaled1802.toList = true := Eq.refl true

private theorem margin1802 : marginCheck 15 (adjData adj1802) scaled1802.toList = true := Eq.refl true

private def vertices1802 : Vector code1802.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1802.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1802.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1802.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1802.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1802.extra 0))⟩]

private def edges1802 : List (code1802.Vertex × code1802.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1802.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1802.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1802.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1802.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1802.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1802.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1802.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1802.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1802.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1802.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1802.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1802.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1802.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1802.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1802.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1802.extra 4))⟩, Sum.inl 3)]

private theorem increasing1802 : MostafaCompact.increasing (vertices1802.toList.map (vertexKey code1802)) = true := Eq.refl true

private theorem verticesChecked1802 : (letI := codeOrder code1802; vertexVector code1802.Vertex) = vertices1802 :=
  vertexVector_of_increasing code1802 vertices1802 increasing1802

private theorem edgesChecked1802 : ((orderedEdges code1802) == edges1802) = true := Eq.refl true

private theorem adjRaw1802 : ((predecessorsFrom code1802 vertices1802 edges1802).toList == adj1802.toList) = true := Eq.refl true

private theorem adjChecked1802 : (letI := codeOrder code1802; indexedPredecessors code1802.graph) = adj1802 := by
  rw [← predecessorsFrom_eq, verticesChecked1802, beq_iff_eq.mp edgesChecked1802]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1802)

private theorem serial1802 : serialCode code1802 = [23, 288, 304, 562, 562] := Eq.refl [23, 288, 304, 562, 562]

private theorem decoded1802 : decodeKey 4 [23, 288, 304, 562, 562] = some code1802 := by
  rw [← serial1802]
  exact decodeKey_serial code1802 (by decide) (by decide +kernel)

private def code1803 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 1, 0, 3].get⟩

private def adj1803 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 5, 10], [4, 7, 12], [3, 8], [2, 5], [6, 9], [8, 13], [4, 11], [10, 12], [5, 11], [9, 14], [2, 13]]

private def witness1803 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (10, 2), (3, 1), (9, 1), (4, 1), (5, 1), (10, 1), (11, 1), (11, 2), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (9, 2), (2, 1), (8, 1), (3, 1), (4, 1), (9, 1), (10, 1), (10, 2), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (2, 2), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (8, 2), (1, 1), (7, 1), (2, 1), (3, 1), (8, 1), (9, 1), (9, 2), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (1, 1), (6, 1), (2, 2), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(10, 2), (9, 2), (2, 2), (8, 2), (1, 1), (0, 1), (7, 2), (1, 1), (6, 2), (5, 2), (2, 1), (2, 1), (1, 1), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (7, 2), (0, 1), (6, 1), (1, 1), (2, 1), (7, 1), (8, 1), (8, 2), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 2), (1, 1), (6, 1), (0, 1), (5, 1), (4, 1), (3, 2), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (1, 1), (5, 1), (0, 1), (1, 1), (6, 1), (7, 1), (7, 2), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 2), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (2, 1), (7, 1), (3, 2), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1)], #v[(11, 1), (10, 1), (3, 1), (9, 1), (2, 1), (2, 1), (8, 1), (3, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1)], #v[(11, 2), (10, 2), (3, 2), (9, 2), (2, 1), (1, 1), (8, 2), (2, 1), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (5, 2), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 2), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1)]]

private def scaled1803 : Vector Nat 15 := #v[0, 26, 98, 48, 58, 26, 66, 18, 80, 90, 20, 2, 4, 96, 98]

private theorem bfs1803 : bfsCheck 15 (adjData adj1803) (witnessData witness1803) = true := Eq.refl true

private theorem scores1803 : scoresCheck 15 2 (witnessData witness1803) scaled1803.toList = true := Eq.refl true

private theorem margin1803 : marginCheck 15 (adjData adj1803) scaled1803.toList = true := Eq.refl true

private def vertices1803 : Vector code1803.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1803.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1803.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1803.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1803.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1803.extra 0))⟩]

private def edges1803 : List (code1803.Vertex × code1803.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1803.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1803.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1803.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1803.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1803.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1803.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1803.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1803.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1803.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1803.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1803.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1803.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1803.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1803.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1803.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1803.extra 4))⟩, Sum.inl 3)]

private theorem increasing1803 : MostafaCompact.increasing (vertices1803.toList.map (vertexKey code1803)) = true := Eq.refl true

private theorem verticesChecked1803 : (letI := codeOrder code1803; vertexVector code1803.Vertex) = vertices1803 :=
  vertexVector_of_increasing code1803 vertices1803 increasing1803

private theorem edgesChecked1803 : ((orderedEdges code1803) == edges1803) = true := Eq.refl true

private theorem adjRaw1803 : ((predecessorsFrom code1803 vertices1803 edges1803).toList == adj1803.toList) = true := Eq.refl true

private theorem adjChecked1803 : (letI := codeOrder code1803; indexedPredecessors code1803.graph) = adj1803 := by
  rw [← predecessorsFrom_eq, verticesChecked1803, beq_iff_eq.mp edgesChecked1803]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1803)

private theorem serial1803 : serialCode code1803 = [23, 288, 305, 560, 563] := Eq.refl [23, 288, 305, 560, 563]

private theorem decoded1803 : decodeKey 4 [23, 288, 305, 560, 563] = some code1803 := by
  rw [← serial1803]
  exact decodeKey_serial code1803 (by decide) (by decide +kernel)

private def code1804 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 1, 1, 2].get⟩

private def adj1804 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 9, 11], [7, 9, 12], [3, 8], [2, 5], [6, 10], [4, 5], [8, 13], [4, 12], [5, 11], [10, 14], [2, 13]]

private def witness1804 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (10, 1), (3, 1), (9, 1), (4, 1), (10, 1), (5, 1), (10, 1), (11, 2), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (9, 1), (2, 1), (8, 1), (3, 1), (9, 1), (4, 1), (9, 1), (10, 2), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (8, 1), (1, 1), (7, 1), (2, 1), (8, 1), (3, 1), (8, 1), (9, 2), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (2, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (2, 1), (0, 1), (7, 1), (1, 1), (6, 1), (1, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (7, 1), (0, 1), (6, 1), (1, 1), (7, 1), (2, 1), (7, 1), (8, 2), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 1), (1, 1), (6, 1), (0, 1), (5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (1, 1), (5, 1), (0, 1), (6, 1), (1, 1), (6, 1), (7, 2), (2, 1), (3, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (1, 1), (7, 1), (2, 1), (6, 1), (0, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (5, 1), (0, 1), (5, 1), (6, 2), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (2, 1), (7, 1), (3, 2), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(11, 2), (10, 2), (3, 2), (9, 2), (2, 1), (1, 1), (8, 2), (2, 1), (7, 2), (2, 1), (6, 2), (1, 1), (0, 1), (5, 2), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (5, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1)]]

private def scaled1804 : Vector Nat 15 := #v[0, 26, 99, 48, 48, 16, 66, 27, 80, 2, 90, 11, 3, 96, 98]

private theorem bfs1804 : bfsCheck 15 (adjData adj1804) (witnessData witness1804) = true := Eq.refl true

private theorem scores1804 : scoresCheck 15 2 (witnessData witness1804) scaled1804.toList = true := Eq.refl true

private theorem margin1804 : marginCheck 15 (adjData adj1804) scaled1804.toList = true := Eq.refl true

private def vertices1804 : Vector code1804.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1804.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1804.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1804.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1804.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1804.extra 0))⟩]

private def edges1804 : List (code1804.Vertex × code1804.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1804.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1804.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1804.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1804.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1804.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1804.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1804.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1804.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1804.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1804.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1804.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1804.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1804.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1804.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1804.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1804.extra 4))⟩, Sum.inl 3)]

private theorem increasing1804 : MostafaCompact.increasing (vertices1804.toList.map (vertexKey code1804)) = true := Eq.refl true

private theorem verticesChecked1804 : (letI := codeOrder code1804; vertexVector code1804.Vertex) = vertices1804 :=
  vertexVector_of_increasing code1804 vertices1804 increasing1804

private theorem edgesChecked1804 : ((orderedEdges code1804) == edges1804) = true := Eq.refl true

private theorem adjRaw1804 : ((predecessorsFrom code1804 vertices1804 edges1804).toList == adj1804.toList) = true := Eq.refl true

private theorem adjChecked1804 : (letI := codeOrder code1804; indexedPredecessors code1804.graph) = adj1804 := by
  rw [← predecessorsFrom_eq, verticesChecked1804, beq_iff_eq.mp edgesChecked1804]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1804)

private theorem serial1804 : serialCode code1804 = [23, 288, 305, 561, 562] := Eq.refl [23, 288, 305, 561, 562]

private theorem decoded1804 : decodeKey 4 [23, 288, 305, 561, 562] = some code1804 := by
  rw [← serial1804]
  exact decodeKey_serial code1804 (by decide) (by decide +kernel)

private def code1805 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 2, 0, 2].get⟩

private def adj1805 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 5, 11], [4, 8, 12], [3, 9], [2, 8], [5, 7], [6, 10], [9, 13], [4, 12], [5, 11], [10, 14], [2, 13]]

private def witness1805 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (10, 1), (3, 1), (9, 1), (10, 1), (4, 1), (5, 1), (10, 1), (11, 2), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (9, 1), (2, 1), (8, 1), (9, 1), (3, 1), (4, 1), (9, 1), (10, 2), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (8, 1), (1, 1), (7, 1), (8, 1), (2, 1), (3, 1), (8, 1), (9, 2), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (1, 1), (6, 1), (2, 1), (2, 1), (5, 1), (4, 1), (1, 1), (2, 2), (3, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (0, 1), (7, 1), (2, 1), (1, 1), (6, 1), (5, 1), (2, 2), (1, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (7, 1), (0, 1), (6, 1), (7, 1), (1, 1), (2, 1), (7, 1), (8, 2), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (2, 1), (1, 1), (7, 1), (1, 1), (0, 1), (6, 1), (5, 1), (3, 2), (2, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (1, 1), (5, 1), (6, 1), (0, 1), (1, 1), (6, 1), (7, 2), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (1, 1), (0, 1), (5, 1), (6, 2), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (2, 2), (7, 1), (3, 1), (3, 2), (6, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(11, 2), (10, 2), (3, 2), (9, 2), (2, 2), (1, 1), (8, 2), (3, 1), (2, 1), (7, 2), (6, 2), (1, 1), (0, 1), (5, 2), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1)]]

private def scaled1805 : Vector Nat 15 := #v[0, 26, 100, 48, 58, 18, 66, 18, 4, 80, 90, 10, 2, 96, 98]

private theorem bfs1805 : bfsCheck 15 (adjData adj1805) (witnessData witness1805) = true := Eq.refl true

private theorem scores1805 : scoresCheck 15 2 (witnessData witness1805) scaled1805.toList = true := Eq.refl true

private theorem margin1805 : marginCheck 15 (adjData adj1805) scaled1805.toList = true := Eq.refl true

private def vertices1805 : Vector code1805.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1805.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1805.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1805.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1805.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1805.extra 0))⟩]

private def edges1805 : List (code1805.Vertex × code1805.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1805.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1805.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1805.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1805.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1805.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1805.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1805.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1805.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1805.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1805.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1805.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1805.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1805.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1805.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1805.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1805.extra 4))⟩, Sum.inl 3)]

private theorem increasing1805 : MostafaCompact.increasing (vertices1805.toList.map (vertexKey code1805)) = true := Eq.refl true

private theorem verticesChecked1805 : (letI := codeOrder code1805; vertexVector code1805.Vertex) = vertices1805 :=
  vertexVector_of_increasing code1805 vertices1805 increasing1805

private theorem edgesChecked1805 : ((orderedEdges code1805) == edges1805) = true := Eq.refl true

private theorem adjRaw1805 : ((predecessorsFrom code1805 vertices1805 edges1805).toList == adj1805.toList) = true := Eq.refl true

private theorem adjChecked1805 : (letI := codeOrder code1805; indexedPredecessors code1805.graph) = adj1805 := by
  rw [← predecessorsFrom_eq, verticesChecked1805, beq_iff_eq.mp edgesChecked1805]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1805)

private theorem serial1805 : serialCode code1805 = [23, 288, 306, 560, 562] := Eq.refl [23, 288, 306, 560, 562]

private theorem decoded1805 : decodeKey 4 [23, 288, 306, 560, 562] = some code1805 := by
  rw [← serial1805]
  exact decodeKey_serial code1805 (by decide) (by decide +kernel)

private def code1806 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 2, 1, 1].get⟩

private def adj1806 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 10, 12], [8, 10, 12], [3, 9], [2, 8], [5, 7], [6, 11], [4, 5], [9, 13], [4, 5], [11, 14], [2, 13]]

private def witness1806 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (11, 3), (3, 1), (9, 1), (10, 1), (4, 1), (10, 1), (5, 1), (10, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (10, 3), (2, 1), (8, 1), (9, 1), (3, 1), (9, 1), (4, 1), (9, 1), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (3, 3), (5, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (9, 3), (1, 1), (7, 1), (8, 1), (2, 1), (8, 1), (3, 1), (8, 1), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (2, 2), (6, 1), (2, 1), (3, 3), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1)], #v[(11, 3), (10, 3), (3, 3), (9, 3), (2, 2), (0, 1), (8, 3), (2, 1), (1, 1), (7, 3), (1, 1), (6, 3), (1, 1), (5, 3), (4, 3)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (8, 3), (0, 1), (6, 1), (7, 1), (1, 1), (7, 1), (2, 1), (7, 1), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (5, 1), (3, 2), (4, 1), (3, 2), (3, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (3, 3), (1, 1), (7, 1), (1, 1), (0, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (7, 3), (1, 1), (5, 1), (6, 1), (0, 1), (6, 1), (1, 1), (6, 1), (2, 1), (3, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (1, 1), (7, 1), (3, 2), (2, 1), (6, 1), (0, 1), (5, 1), (2, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (6, 3), (2, 1), (4, 1), (5, 1), (1, 1), (5, 1), (0, 1), (5, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (1, 1), (7, 1), (3, 2), (2, 1), (6, 1), (2, 2), (5, 1), (0, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 3), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (4, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (4, 3), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled1806 : Vector Nat 15 := #v[0, 78, 302, 144, 153, 25, 198, 74, 30, 240, 23, 270, 23, 288, 294]

private theorem bfs1806 : bfsCheck 15 (adjData adj1806) (witnessData witness1806) = true := Eq.refl true

private theorem scores1806 : scoresCheck 15 6 (witnessData witness1806) scaled1806.toList = true := Eq.refl true

private theorem margin1806 : marginCheck 15 (adjData adj1806) scaled1806.toList = true := Eq.refl true

private def vertices1806 : Vector code1806.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1806.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1806.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1806.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1806.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1806.extra 0))⟩]

private def edges1806 : List (code1806.Vertex × code1806.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1806.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1806.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1806.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1806.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1806.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1806.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1806.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1806.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1806.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1806.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1806.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1806.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1806.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1806.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1806.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1806.extra 4))⟩, Sum.inl 3)]

private theorem increasing1806 : MostafaCompact.increasing (vertices1806.toList.map (vertexKey code1806)) = true := Eq.refl true

private theorem verticesChecked1806 : (letI := codeOrder code1806; vertexVector code1806.Vertex) = vertices1806 :=
  vertexVector_of_increasing code1806 vertices1806 increasing1806

private theorem edgesChecked1806 : ((orderedEdges code1806) == edges1806) = true := Eq.refl true

private theorem adjRaw1806 : ((predecessorsFrom code1806 vertices1806 edges1806).toList == adj1806.toList) = true := Eq.refl true

private theorem adjChecked1806 : (letI := codeOrder code1806; indexedPredecessors code1806.graph) = adj1806 := by
  rw [← predecessorsFrom_eq, verticesChecked1806, beq_iff_eq.mp edgesChecked1806]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1806)

private theorem serial1806 : serialCode code1806 = [23, 288, 306, 561, 561] := Eq.refl [23, 288, 306, 561, 561]

private theorem decoded1806 : decodeKey 4 [23, 288, 306, 561, 561] = some code1806 := by
  rw [← serial1806]
  exact decodeKey_serial code1806 (by decide) (by decide +kernel)

private def code1807 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 1, 1, 0, 2].get⟩

private def adj1807 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 14], [1, 7], [5, 6, 11], [2, 4], [4, 8, 12], [3, 9], [2, 6], [7, 10], [9, 13], [4, 12], [6, 11], [10, 14], [2, 13]]

private def witness1807 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (10, 1), (9, 1), (10, 1), (3, 1), (9, 1), (4, 1), (5, 1), (11, 1), (11, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (9, 1), (8, 1), (9, 1), (2, 1), (8, 1), (3, 1), (4, 1), (10, 1), (10, 1), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (2, 1), (1, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (8, 1), (7, 1), (8, 1), (1, 1), (7, 1), (2, 1), (3, 1), (9, 1), (9, 1), (4, 1), (5, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (0, 1), (1, 1), (1, 1), (7, 1), (2, 1), (6, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (1, 1), (0, 1), (2, 1), (6, 1), (2, 1), (5, 1), (4, 1), (2, 1), (3, 2), (3, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (2, 1), (0, 1), (7, 1), (1, 1), (6, 1), (5, 1), (2, 2), (1, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (7, 1), (6, 1), (7, 1), (0, 1), (6, 1), (1, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 1), (2, 1), (1, 1), (6, 1), (0, 1), (5, 1), (4, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1)], #v[(11, 1), (10, 1), (3, 1), (9, 1), (1, 1), (2, 1), (2, 2), (8, 1), (3, 2), (7, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1)], #v[(11, 1), (10, 1), (3, 1), (9, 1), (2, 2), (3, 2), (1, 1), (8, 1), (2, 1), (7, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1)]]

private def scaled1807 : Vector Nat 15 := #v[0, 26, 98, 48, 26, 36, 26, 66, 36, 80, 90, 2, 2, 96, 98]

private theorem bfs1807 : bfsCheck 15 (adjData adj1807) (witnessData witness1807) = true := Eq.refl true

private theorem scores1807 : scoresCheck 15 2 (witnessData witness1807) scaled1807.toList = true := Eq.refl true

private theorem margin1807 : marginCheck 15 (adjData adj1807) scaled1807.toList = true := Eq.refl true

private def vertices1807 : Vector code1807.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1807.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1807.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1807.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1807.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1807.extra 0))⟩]

private def edges1807 : List (code1807.Vertex × code1807.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1807.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1807.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1807.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1807.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1807.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1807.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1807.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1807.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1807.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1807.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1807.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1807.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1807.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1807.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1807.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1807.extra 4))⟩, Sum.inl 3)]

private theorem increasing1807 : MostafaCompact.increasing (vertices1807.toList.map (vertexKey code1807)) = true := Eq.refl true

private theorem verticesChecked1807 : (letI := codeOrder code1807; vertexVector code1807.Vertex) = vertices1807 :=
  vertexVector_of_increasing code1807 vertices1807 increasing1807

private theorem edgesChecked1807 : ((orderedEdges code1807) == edges1807) = true := Eq.refl true

private theorem adjRaw1807 : ((predecessorsFrom code1807 vertices1807 edges1807).toList == adj1807.toList) = true := Eq.refl true

private theorem adjChecked1807 : (letI := codeOrder code1807; indexedPredecessors code1807.graph) = adj1807 := by
  rw [← predecessorsFrom_eq, verticesChecked1807, beq_iff_eq.mp edgesChecked1807]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1807)

private theorem serial1807 : serialCode code1807 = [23, 289, 305, 560, 562] := Eq.refl [23, 289, 305, 560, 562]

private theorem decoded1807 : decodeKey 4 [23, 289, 305, 560, 562] = some code1807 := by
  rw [← serial1807]
  exact decodeKey_serial code1807 (by decide) (by decide +kernel)

private def code1808 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 1, 1, 1, 1].get⟩

private def adj1808 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 14], [1, 7], [5, 10, 12], [2, 4], [8, 10, 12], [3, 9], [2, 6], [7, 11], [4, 6], [9, 13], [4, 6], [11, 14], [2, 13]]

private def witness1808 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (10, 1), (9, 1), (10, 1), (3, 1), (9, 1), (4, 1), (11, 2), (5, 1), (11, 2), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (9, 1), (8, 1), (9, 1), (2, 1), (8, 1), (3, 1), (10, 2), (4, 1), (10, 2), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (2, 1), (1, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 2), (3, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (8, 1), (7, 1), (8, 1), (1, 1), (7, 1), (2, 1), (9, 2), (3, 1), (9, 2), (4, 1), (5, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (0, 1), (1, 1), (2, 2), (7, 1), (3, 3), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (1, 1), (0, 1), (3, 3), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (2, 2), (3, 3), (0, 1), (7, 1), (1, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (7, 1), (6, 1), (7, 1), (0, 1), (6, 1), (1, 1), (8, 2), (2, 1), (8, 2), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (3, 3), (2, 1), (1, 1), (6, 1), (0, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (1, 1), (5, 1), (0, 1), (7, 2), (1, 1), (7, 2), (2, 1), (3, 1)], #v[(11, 2), (10, 2), (3, 2), (9, 2), (1, 1), (2, 1), (1, 1), (8, 2), (2, 1), (7, 2), (0, 1), (6, 2), (2, 2), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (6, 2), (0, 1), (6, 2), (1, 1), (2, 1)], #v[(11, 2), (10, 2), (3, 2), (9, 2), (1, 1), (2, 1), (1, 1), (8, 2), (2, 1), (7, 2), (2, 2), (6, 2), (0, 1), (5, 2), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (5, 2), (1, 1), (5, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (2, 1), (4, 2), (1, 1), (0, 1)]]

private def scaled1808 : Vector Nat 15 := #v[0, 78, 298, 144, 73, 110, 73, 198, 110, 240, 7, 270, 7, 288, 294]

private theorem bfs1808 : bfsCheck 15 (adjData adj1808) (witnessData witness1808) = true := Eq.refl true

private theorem scores1808 : scoresCheck 15 6 (witnessData witness1808) scaled1808.toList = true := Eq.refl true

private theorem margin1808 : marginCheck 15 (adjData adj1808) scaled1808.toList = true := Eq.refl true

private def vertices1808 : Vector code1808.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1808.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1808.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1808.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1808.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1808.extra 0))⟩]

private def edges1808 : List (code1808.Vertex × code1808.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1808.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1808.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1808.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1808.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1808.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1808.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1808.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1808.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1808.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1808.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1808.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1808.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1808.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1808.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1808.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1808.extra 4))⟩, Sum.inl 3)]

private theorem increasing1808 : MostafaCompact.increasing (vertices1808.toList.map (vertexKey code1808)) = true := Eq.refl true

private theorem verticesChecked1808 : (letI := codeOrder code1808; vertexVector code1808.Vertex) = vertices1808 :=
  vertexVector_of_increasing code1808 vertices1808 increasing1808

private theorem edgesChecked1808 : ((orderedEdges code1808) == edges1808) = true := Eq.refl true

private theorem adjRaw1808 : ((predecessorsFrom code1808 vertices1808 edges1808).toList == adj1808.toList) = true := Eq.refl true

private theorem adjChecked1808 : (letI := codeOrder code1808; indexedPredecessors code1808.graph) = adj1808 := by
  rw [← predecessorsFrom_eq, verticesChecked1808, beq_iff_eq.mp edgesChecked1808]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1808)

private theorem serial1808 : serialCode code1808 = [23, 289, 305, 561, 561] := Eq.refl [23, 289, 305, 561, 561]

private theorem decoded1808 : decodeKey 4 [23, 289, 305, 561, 561] = some code1808 := by
  rw [← serial1808]
  exact decodeKey_serial code1808 (by decide) (by decide +kernel)

private def code1809 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[8, 0, 0, 0, 3].get⟩

private def adj1809 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 14], [1, 6], [2, 5, 9], [2, 4, 11], [3, 7], [6, 8], [7, 12], [4, 10], [9, 11], [5, 10], [8, 13], [12, 14], [2, 13]]

private def witness1809 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (9, 1), (2, 1), (10, 1), (10, 1), (3, 1), (4, 1), (5, 1), (11, 1), (12, 2), (11, 1), (6, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (8, 1), (1, 1), (9, 1), (9, 1), (2, 1), (3, 1), (4, 1), (10, 1), (11, 2), (10, 1), (5, 1), (6, 1), (7, 1)], #v[(9, 1), (8, 1), (0, 1), (7, 1), (1, 1), (1, 1), (6, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (7, 1), (0, 1), (8, 1), (8, 1), (1, 1), (2, 1), (3, 1), (9, 1), (10, 2), (9, 1), (4, 1), (5, 1), (6, 1)], #v[(10, 1), (9, 1), (1, 1), (8, 1), (0, 1), (1, 1), (7, 1), (6, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(10, 1), (9, 1), (1, 1), (8, 1), (1, 1), (0, 1), (7, 1), (6, 1), (5, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (6, 1), (1, 1), (7, 1), (7, 1), (0, 1), (1, 1), (2, 1), (8, 1), (9, 2), (8, 1), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (2, 1), (6, 1), (6, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 1), (3, 1)], #v[(11, 1), (10, 1), (2, 1), (9, 1), (1, 1), (2, 1), (8, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 1), (5, 1), (4, 1), (3, 1)], #v[(12, 2), (11, 2), (3, 2), (10, 2), (2, 1), (2, 1), (9, 2), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1), (6, 2), (5, 2), (4, 2)], #v[(11, 1), (10, 1), (2, 1), (9, 1), (2, 1), (1, 1), (8, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1809 : Vector Nat 15 := #v[0, 26, 90, 48, 32, 32, 66, 80, 90, 12, 2, 12, 96, 98, 96]

private theorem bfs1809 : bfsCheck 15 (adjData adj1809) (witnessData witness1809) = true := Eq.refl true

private theorem scores1809 : scoresCheck 15 2 (witnessData witness1809) scaled1809.toList = true := Eq.refl true

private theorem margin1809 : marginCheck 15 (adjData adj1809) scaled1809.toList = true := Eq.refl true

private def vertices1809 : Vector code1809.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1809.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1809.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1809.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1809.extra 0))⟩]

private def edges1809 : List (code1809.Vertex × code1809.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1809.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1809.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1809.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1809.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1809.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1809.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1809.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1809.extra 0))⟩), (Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1809.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1809.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1809.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1809.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1809.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1809.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1809.extra 4))⟩, Sum.inl 3)]

private theorem increasing1809 : MostafaCompact.increasing (vertices1809.toList.map (vertexKey code1809)) = true := Eq.refl true

private theorem verticesChecked1809 : (letI := codeOrder code1809; vertexVector code1809.Vertex) = vertices1809 :=
  vertexVector_of_increasing code1809 vertices1809 increasing1809

private theorem edgesChecked1809 : ((orderedEdges code1809) == edges1809) = true := Eq.refl true

private theorem adjRaw1809 : ((predecessorsFrom code1809 vertices1809 edges1809).toList == adj1809.toList) = true := Eq.refl true

private theorem adjChecked1809 : (letI := codeOrder code1809; indexedPredecessors code1809.graph) = adj1809 := by
  rw [← predecessorsFrom_eq, verticesChecked1809, beq_iff_eq.mp edgesChecked1809]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1809)

private theorem serial1809 : serialCode code1809 = [24, 288, 304, 560, 563] := Eq.refl [24, 288, 304, 560, 563]

private theorem decoded1809 : decodeKey 4 [24, 288, 304, 560, 563] = some code1809 := by
  rw [← serial1809]
  exact decodeKey_serial code1809 (by decide) (by decide +kernel)

private def code1810 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[8, 0, 0, 1, 2].get⟩

private def adj1810 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 14], [1, 6], [2, 8, 10], [2, 8, 11], [3, 7], [6, 9], [4, 5], [7, 12], [4, 11], [5, 10], [9, 13], [12, 14], [2, 13]]

private def witness1810 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (9, 1), (2, 1), (10, 1), (10, 1), (3, 1), (4, 1), (11, 2), (5, 1), (11, 1), (11, 1), (6, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (8, 1), (1, 1), (9, 1), (9, 1), (2, 1), (3, 1), (10, 2), (4, 1), (10, 1), (10, 1), (5, 1), (6, 1), (7, 1)], #v[(9, 1), (8, 1), (0, 1), (7, 1), (1, 1), (1, 1), (6, 1), (5, 1), (2, 2), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (7, 1), (0, 1), (8, 1), (8, 1), (1, 1), (2, 1), (9, 2), (3, 1), (9, 1), (9, 1), (4, 1), (5, 1), (6, 1)], #v[(10, 1), (9, 1), (1, 1), (8, 1), (0, 1), (2, 2), (7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(10, 1), (9, 1), (1, 1), (8, 1), (2, 2), (0, 1), (7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (6, 1), (1, 1), (7, 1), (7, 1), (0, 1), (1, 1), (8, 2), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (2, 1), (6, 1), (6, 1), (1, 1), (0, 1), (7, 2), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (4, 1)], #v[(11, 2), (10, 2), (2, 2), (9, 2), (1, 1), (1, 1), (8, 2), (7, 2), (0, 1), (6, 2), (2, 1), (2, 1), (5, 2), (4, 2), (3, 2)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1), (2, 1), (1, 1), (6, 2), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (3, 1)], #v[(11, 1), (10, 1), (2, 1), (9, 1), (1, 1), (2, 1), (8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1)], #v[(11, 1), (10, 1), (2, 1), (9, 1), (2, 1), (1, 1), (8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (5, 2), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 2), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (5, 1), (4, 1), (3, 2), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1810 : Vector Nat 15 := #v[0, 26, 91, 48, 32, 32, 66, 80, 1, 90, 2, 2, 96, 98, 96]

private theorem bfs1810 : bfsCheck 15 (adjData adj1810) (witnessData witness1810) = true := Eq.refl true

private theorem scores1810 : scoresCheck 15 2 (witnessData witness1810) scaled1810.toList = true := Eq.refl true

private theorem margin1810 : marginCheck 15 (adjData adj1810) scaled1810.toList = true := Eq.refl true

private def vertices1810 : Vector code1810.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1810.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1810.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1810.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1810.extra 0))⟩]

private def edges1810 : List (code1810.Vertex × code1810.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1810.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1810.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1810.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1810.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1810.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1810.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1810.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1810.extra 0))⟩), (Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1810.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1810.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1810.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1810.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1810.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1810.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1810.extra 4))⟩, Sum.inl 3)]

private theorem increasing1810 : MostafaCompact.increasing (vertices1810.toList.map (vertexKey code1810)) = true := Eq.refl true

private theorem verticesChecked1810 : (letI := codeOrder code1810; vertexVector code1810.Vertex) = vertices1810 :=
  vertexVector_of_increasing code1810 vertices1810 increasing1810

private theorem edgesChecked1810 : ((orderedEdges code1810) == edges1810) = true := Eq.refl true

private theorem adjRaw1810 : ((predecessorsFrom code1810 vertices1810 edges1810).toList == adj1810.toList) = true := Eq.refl true

private theorem adjChecked1810 : (letI := codeOrder code1810; indexedPredecessors code1810.graph) = adj1810 := by
  rw [← predecessorsFrom_eq, verticesChecked1810, beq_iff_eq.mp edgesChecked1810]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1810)

private theorem serial1810 : serialCode code1810 = [24, 288, 304, 561, 562] := Eq.refl [24, 288, 304, 561, 562]

private theorem decoded1810 : decodeKey 4 [24, 288, 304, 561, 562] = some code1810 := by
  rw [← serial1810]
  exact decodeKey_serial code1810 (by decide) (by decide +kernel)

private def code1811 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[8, 0, 1, 0, 2].get⟩

private def adj1811 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 5, 10], [4, 7, 11], [3, 8], [2, 5], [6, 9], [8, 12], [4, 11], [5, 10], [9, 13], [12, 14], [2, 13]]

private def witness1811 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (9, 1), (2, 1), (10, 1), (11, 2), (3, 1), (10, 1), (4, 1), (5, 1), (11, 1), (12, 3), (6, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (8, 1), (1, 1), (9, 1), (10, 2), (2, 1), (9, 1), (3, 1), (4, 1), (10, 1), (11, 3), (5, 1), (6, 1), (7, 1)], #v[(9, 1), (8, 1), (0, 1), (7, 1), (1, 1), (2, 2), (6, 1), (1, 1), (5, 1), (4, 1), (2, 1), (3, 3), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (7, 1), (0, 1), (8, 1), (9, 2), (1, 1), (8, 1), (2, 1), (3, 1), (9, 1), (10, 3), (4, 1), (5, 1), (6, 1)], #v[(10, 1), (9, 1), (1, 1), (8, 1), (0, 1), (1, 1), (7, 1), (2, 2), (6, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 1), (2, 1)], #v[(11, 2), (10, 2), (2, 2), (9, 2), (1, 1), (0, 1), (8, 2), (1, 1), (7, 2), (6, 2), (2, 2), (1, 1), (5, 2), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (6, 1), (1, 1), (7, 1), (8, 2), (0, 1), (7, 1), (1, 1), (2, 1), (8, 1), (9, 3), (3, 1), (4, 1), (5, 1)], #v[(10, 1), (9, 1), (1, 1), (8, 1), (2, 2), (1, 1), (7, 1), (0, 1), (6, 1), (5, 1), (3, 3), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (5, 1), (2, 1), (6, 1), (7, 2), (1, 1), (6, 1), (0, 1), (1, 1), (7, 1), (8, 3), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (2, 1), (5, 1), (1, 1), (0, 1), (6, 1), (7, 3), (1, 1), (2, 1), (3, 1)], #v[(11, 1), (10, 1), (2, 1), (9, 1), (1, 1), (2, 2), (8, 1), (3, 3), (7, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1)], #v[(12, 3), (11, 3), (3, 3), (10, 3), (2, 2), (1, 1), (9, 3), (2, 1), (8, 3), (7, 3), (1, 1), (0, 1), (6, 3), (5, 3), (4, 3)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (3, 1), (4, 1), (2, 1), (1, 1), (5, 1), (6, 3), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 2), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 3), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (3, 2), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 3), (2, 1), (1, 1), (0, 1)]]

private def scaled1811 : Vector Nat 15 := #v[0, 78, 275, 144, 137, 56, 198, 50, 240, 270, 23, 5, 288, 294, 288]

private theorem bfs1811 : bfsCheck 15 (adjData adj1811) (witnessData witness1811) = true := Eq.refl true

private theorem scores1811 : scoresCheck 15 6 (witnessData witness1811) scaled1811.toList = true := Eq.refl true

private theorem margin1811 : marginCheck 15 (adjData adj1811) scaled1811.toList = true := Eq.refl true

private def vertices1811 : Vector code1811.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1811.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1811.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1811.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1811.extra 0))⟩]

private def edges1811 : List (code1811.Vertex × code1811.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1811.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1811.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1811.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1811.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1811.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1811.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1811.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1811.extra 0))⟩), (Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1811.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1811.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1811.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1811.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1811.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1811.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1811.extra 4))⟩, Sum.inl 3)]

private theorem increasing1811 : MostafaCompact.increasing (vertices1811.toList.map (vertexKey code1811)) = true := Eq.refl true

private theorem verticesChecked1811 : (letI := codeOrder code1811; vertexVector code1811.Vertex) = vertices1811 :=
  vertexVector_of_increasing code1811 vertices1811 increasing1811

private theorem edgesChecked1811 : ((orderedEdges code1811) == edges1811) = true := Eq.refl true

private theorem adjRaw1811 : ((predecessorsFrom code1811 vertices1811 edges1811).toList == adj1811.toList) = true := Eq.refl true

private theorem adjChecked1811 : (letI := codeOrder code1811; indexedPredecessors code1811.graph) = adj1811 := by
  rw [← predecessorsFrom_eq, verticesChecked1811, beq_iff_eq.mp edgesChecked1811]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1811)

private theorem serial1811 : serialCode code1811 = [24, 288, 305, 560, 562] := Eq.refl [24, 288, 305, 560, 562]

private theorem decoded1811 : decodeKey 4 [24, 288, 305, 560, 562] = some code1811 := by
  rw [← serial1811]
  exact decodeKey_serial code1811 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1800).take 12 = [[23, 288, 304, 560, 564], [23, 288, 304, 561, 563], [23, 288, 304, 562, 562], [23, 288, 305, 560, 563], [23, 288, 305, 561, 562], [23, 288, 306, 560, 562], [23, 288, 306, 561, 561], [23, 289, 305, 560, 562], [23, 289, 305, 561, 561], [24, 288, 304, 560, 563], [24, 288, 304, 561, 562], [24, 288, 305, 560, 562]] :=
  Eq.refl [[23, 288, 304, 560, 564], [23, 288, 304, 561, 563], [23, 288, 304, 562, 562], [23, 288, 305, 560, 563], [23, 288, 305, 561, 562], [23, 288, 306, 560, 562], [23, 288, 306, 561, 561], [23, 289, 305, 560, 562], [23, 289, 305, 561, 561], [24, 288, 304, 560, 563], [24, 288, 304, 561, 562], [24, 288, 305, 560, 562]]

theorem slice1800 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1800 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1800 (MostafaFinal.strict_of_compact code1800 adj1800 witness1800
    scaled1800 2 adjChecked1800.symm bfs1800 scores1800 margin1800)
  (scoresOn_cons decoded1801 (MostafaFinal.strict_of_compact code1801 adj1801 witness1801
    scaled1801 6 adjChecked1801.symm bfs1801 scores1801 margin1801)
  (scoresOn_cons decoded1802 (MostafaFinal.strict_of_compact code1802 adj1802 witness1802
    scaled1802 2 adjChecked1802.symm bfs1802 scores1802 margin1802)
  (scoresOn_cons decoded1803 (MostafaFinal.strict_of_compact code1803 adj1803 witness1803
    scaled1803 2 adjChecked1803.symm bfs1803 scores1803 margin1803)
  (scoresOn_cons decoded1804 (MostafaFinal.strict_of_compact code1804 adj1804 witness1804
    scaled1804 2 adjChecked1804.symm bfs1804 scores1804 margin1804)
  (scoresOn_cons decoded1805 (MostafaFinal.strict_of_compact code1805 adj1805 witness1805
    scaled1805 2 adjChecked1805.symm bfs1805 scores1805 margin1805)
  (scoresOn_cons decoded1806 (MostafaFinal.strict_of_compact code1806 adj1806 witness1806
    scaled1806 6 adjChecked1806.symm bfs1806 scores1806 margin1806)
  (scoresOn_cons decoded1807 (MostafaFinal.strict_of_compact code1807 adj1807 witness1807
    scaled1807 2 adjChecked1807.symm bfs1807 scores1807 margin1807)
  (scoresOn_cons decoded1808 (MostafaFinal.strict_of_compact code1808 adj1808 witness1808
    scaled1808 6 adjChecked1808.symm bfs1808 scores1808 margin1808)
  (scoresOn_cons decoded1809 (MostafaFinal.strict_of_compact code1809 adj1809 witness1809
    scaled1809 2 adjChecked1809.symm bfs1809 scores1809 margin1809)
  (scoresOn_cons decoded1810 (MostafaFinal.strict_of_compact code1810 adj1810 witness1810
    scaled1810 2 adjChecked1810.symm bfs1810 scores1810 margin1810)
  (scoresOn_cons decoded1811 (MostafaFinal.strict_of_compact code1811 adj1811 witness1811
    scaled1811 6 adjChecked1811.symm bfs1811 scores1811 margin1811)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1800N12
