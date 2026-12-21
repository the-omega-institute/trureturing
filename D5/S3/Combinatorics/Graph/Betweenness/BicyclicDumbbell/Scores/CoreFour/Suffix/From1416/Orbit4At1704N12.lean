/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1704N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1704 through 1715. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1704N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1704 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 5, 0, 3].get⟩

private def adj1704 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 12], [4, 11, 14], [2, 3], [2, 8], [7, 9], [8, 10], [9, 11], [5, 10], [4, 13], [12, 14], [5, 13]]

private def witness1704 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (2, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1704 : Vector Nat 15 := #v[0, 26, 101, 48, 78, 54, 66, 35, 22, 14, 15, 25, 16, 2, 8]

private theorem bfs1704 : bfsCheck 15 (adjData adj1704) (witnessData witness1704) = true := Eq.refl true

private theorem scores1704 : scoresCheck 15 2 (witnessData witness1704) scaled1704.toList = true := Eq.refl true

private theorem margin1704 : marginCheck 15 (adjData adj1704) scaled1704.toList = true := Eq.refl true

private def vertices1704 : Vector code1704.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1704.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1704.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1704.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1704.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1704.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1704.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1704.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1704.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1704.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1704.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1704.extra 4))⟩]

private def edges1704 : List (code1704.Vertex × code1704.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1704.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1704.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1704.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1704.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1704.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1704.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1704.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1704.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1704.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1704.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1704.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1704.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1704.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1704.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1704.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1704.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1704.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1704.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1704.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1704.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1704.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1704.extra 4))⟩, Sum.inl 3)]

private theorem increasing1704 : MostafaCompact.increasing (vertices1704.toList.map (vertexKey code1704)) = true := Eq.refl true

private theorem verticesChecked1704 : (letI := codeOrder code1704; vertexVector code1704.Vertex) = vertices1704 :=
  vertexVector_of_increasing code1704 vertices1704 increasing1704

private theorem edgesChecked1704 : ((orderedEdges code1704) == edges1704) = true := Eq.refl true

private theorem adjRaw1704 : ((predecessorsFrom code1704 vertices1704 edges1704).toList == adj1704.toList) = true := Eq.refl true

private theorem adjChecked1704 : (letI := codeOrder code1704; indexedPredecessors code1704.graph) = adj1704 := by
  rw [← predecessorsFrom_eq, verticesChecked1704, beq_iff_eq.mp edgesChecked1704]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1704)

private theorem serial1704 : serialCode code1704 = [19, 288, 309, 560, 563] := Eq.refl [19, 288, 309, 560, 563]

private theorem decoded1704 : decodeKey 4 [19, 288, 309, 560, 563] = some code1704 := by
  rw [← serial1704]
  exact decodeKey_serial code1704 (by decide) (by decide +kernel)

private def code1705 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 5, 1, 2].get⟩

private def adj1705 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 11, 13], [11, 12, 14], [2, 3], [2, 8], [7, 9], [8, 10], [9, 12], [4, 5], [5, 10], [4, 14], [5, 13]]

private def witness1705 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (6, 1), (8, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (7, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (6, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1705 : Vector Nat 15 := #v[0, 26, 100, 48, 66, 34, 66, 40, 29, 21, 16, 28, 20, 15, 7]

private theorem bfs1705 : bfsCheck 15 (adjData adj1705) (witnessData witness1705) = true := Eq.refl true

private theorem scores1705 : scoresCheck 15 2 (witnessData witness1705) scaled1705.toList = true := Eq.refl true

private theorem margin1705 : marginCheck 15 (adjData adj1705) scaled1705.toList = true := Eq.refl true

private def vertices1705 : Vector code1705.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1705.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1705.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1705.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1705.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1705.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1705.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1705.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1705.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1705.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1705.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1705.extra 4))⟩]

private def edges1705 : List (code1705.Vertex × code1705.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1705.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1705.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1705.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1705.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1705.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1705.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1705.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1705.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1705.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1705.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1705.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1705.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1705.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1705.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1705.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1705.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1705.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1705.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1705.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1705.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1705.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1705.extra 4))⟩, Sum.inl 3)]

private theorem increasing1705 : MostafaCompact.increasing (vertices1705.toList.map (vertexKey code1705)) = true := Eq.refl true

private theorem verticesChecked1705 : (letI := codeOrder code1705; vertexVector code1705.Vertex) = vertices1705 :=
  vertexVector_of_increasing code1705 vertices1705 increasing1705

private theorem edgesChecked1705 : ((orderedEdges code1705) == edges1705) = true := Eq.refl true

private theorem adjRaw1705 : ((predecessorsFrom code1705 vertices1705 edges1705).toList == adj1705.toList) = true := Eq.refl true

private theorem adjChecked1705 : (letI := codeOrder code1705; indexedPredecessors code1705.graph) = adj1705 := by
  rw [← predecessorsFrom_eq, verticesChecked1705, beq_iff_eq.mp edgesChecked1705]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1705)

private theorem serial1705 : serialCode code1705 = [19, 288, 309, 561, 562] := Eq.refl [19, 288, 309, 561, 562]

private theorem decoded1705 : decodeKey 4 [19, 288, 309, 561, 562] = some code1705 := by
  rw [← serial1705]
  exact decodeKey_serial code1705 (by decide) (by decide +kernel)

private def code1706 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 6, 0, 2].get⟩

private def adj1706 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 12], [4, 13, 14], [2, 3], [2, 8], [7, 9], [8, 10], [9, 11], [10, 14], [4, 13], [5, 12], [5, 11]]

private def witness1706 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (6, 1), (7, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (5, 1), (6, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (4, 1), (5, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (1, 1), (4, 2), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled1706 : Vector Nat 15 := #v[0, 26, 102, 48, 70, 50, 66, 42, 30, 20, 14, 18, 8, 4, 30]

private theorem bfs1706 : bfsCheck 15 (adjData adj1706) (witnessData witness1706) = true := Eq.refl true

private theorem scores1706 : scoresCheck 15 2 (witnessData witness1706) scaled1706.toList = true := Eq.refl true

private theorem margin1706 : marginCheck 15 (adjData adj1706) scaled1706.toList = true := Eq.refl true

private def vertices1706 : Vector code1706.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1706.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1706.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1706.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1706.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1706.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1706.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1706.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1706.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1706.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1706.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1706.extra 2))⟩]

private def edges1706 : List (code1706.Vertex × code1706.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1706.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1706.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1706.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1706.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1706.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1706.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1706.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1706.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1706.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1706.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1706.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1706.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1706.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1706.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1706.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1706.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1706.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1706.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1706.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1706.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1706.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1706.extra 4))⟩, Sum.inl 3)]

private theorem increasing1706 : MostafaCompact.increasing (vertices1706.toList.map (vertexKey code1706)) = true := Eq.refl true

private theorem verticesChecked1706 : (letI := codeOrder code1706; vertexVector code1706.Vertex) = vertices1706 :=
  vertexVector_of_increasing code1706 vertices1706 increasing1706

private theorem edgesChecked1706 : ((orderedEdges code1706) == edges1706) = true := Eq.refl true

private theorem adjRaw1706 : ((predecessorsFrom code1706 vertices1706 edges1706).toList == adj1706.toList) = true := Eq.refl true

private theorem adjChecked1706 : (letI := codeOrder code1706; indexedPredecessors code1706.graph) = adj1706 := by
  rw [← predecessorsFrom_eq, verticesChecked1706, beq_iff_eq.mp edgesChecked1706]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1706)

private theorem serial1706 : serialCode code1706 = [19, 288, 310, 560, 562] := Eq.refl [19, 288, 310, 560, 562]

private theorem decoded1706 : decodeKey 4 [19, 288, 310, 560, 562] = some code1706 := by
  rw [← serial1706]
  exact decodeKey_serial code1706 (by decide) (by decide +kernel)

private def code1707 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 6, 1, 1].get⟩

private def adj1707 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 11, 13], [11, 13, 14], [2, 3], [2, 8], [7, 9], [8, 10], [9, 12], [4, 5], [10, 14], [4, 5], [5, 12]]

private def witness1707 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (6, 1), (9, 3), (6, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (8, 3), (5, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 3), (2, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (7, 3), (4, 1), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (1, 1), (4, 2), (1, 1), (3, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (0, 1), (4, 2), (4, 2), (5, 3), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 3), (3, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (5, 3)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 2), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (5, 3), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(9, 3), (8, 3), (5, 3), (7, 3), (4, 2), (2, 1), (6, 3), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (1, 1), (5, 2), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled1707 : Vector Nat 15 := #v[0, 78, 304, 144, 187, 115, 198, 136, 104, 76, 56, 58, 56, 58, 80]

private theorem bfs1707 : bfsCheck 15 (adjData adj1707) (witnessData witness1707) = true := Eq.refl true

private theorem scores1707 : scoresCheck 15 6 (witnessData witness1707) scaled1707.toList = true := Eq.refl true

private theorem margin1707 : marginCheck 15 (adjData adj1707) scaled1707.toList = true := Eq.refl true

private def vertices1707 : Vector code1707.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1707.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1707.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1707.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1707.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1707.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1707.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1707.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1707.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1707.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1707.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1707.extra 2))⟩]

private def edges1707 : List (code1707.Vertex × code1707.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1707.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1707.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1707.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1707.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1707.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1707.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1707.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1707.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1707.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1707.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1707.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1707.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1707.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1707.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1707.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1707.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1707.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1707.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1707.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1707.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1707.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1707.extra 4))⟩, Sum.inl 3)]

private theorem increasing1707 : MostafaCompact.increasing (vertices1707.toList.map (vertexKey code1707)) = true := Eq.refl true

private theorem verticesChecked1707 : (letI := codeOrder code1707; vertexVector code1707.Vertex) = vertices1707 :=
  vertexVector_of_increasing code1707 vertices1707 increasing1707

private theorem edgesChecked1707 : ((orderedEdges code1707) == edges1707) = true := Eq.refl true

private theorem adjRaw1707 : ((predecessorsFrom code1707 vertices1707 edges1707).toList == adj1707.toList) = true := Eq.refl true

private theorem adjChecked1707 : (letI := codeOrder code1707; indexedPredecessors code1707.graph) = adj1707 := by
  rw [← predecessorsFrom_eq, verticesChecked1707, beq_iff_eq.mp edgesChecked1707]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1707)

private theorem serial1707 : serialCode code1707 = [19, 288, 310, 561, 561] := Eq.refl [19, 288, 310, 561, 561]

private theorem decoded1707 : decodeKey 4 [19, 288, 310, 561, 561] = some code1707 := by
  rw [← serial1707]
  exact decodeKey_serial code1707 (by decide) (by decide +kernel)

private def code1708 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 0, 6].get⟩

private def adj1708 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 8, 14], [2, 3], [2, 6], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [6, 13]]

private def witness1708 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (4, 2), (6, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 2), (5, 2), (3, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1708 : Vector Nat 15 := #v[0, 26, 82, 48, 58, 40, 58, 66, 40, 37, 23, 10, 10, 23, 37]

private theorem bfs1708 : bfsCheck 15 (adjData adj1708) (witnessData witness1708) = true := Eq.refl true

private theorem scores1708 : scoresCheck 15 2 (witnessData witness1708) scaled1708.toList = true := Eq.refl true

private theorem margin1708 : marginCheck 15 (adjData adj1708) scaled1708.toList = true := Eq.refl true

private def vertices1708 : Vector code1708.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1708.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1708.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1708.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1708.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1708.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1708.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1708.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1708.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1708.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1708.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1708.extra 4))⟩]

private def edges1708 : List (code1708.Vertex × code1708.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1708.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1708.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1708.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1708.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1708.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1708.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1708.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1708.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1708.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1708.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1708.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1708.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1708.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1708.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1708.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1708.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1708.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1708.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1708.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1708.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1708.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1708.extra 4))⟩, Sum.inl 3)]

private theorem increasing1708 : MostafaCompact.increasing (vertices1708.toList.map (vertexKey code1708)) = true := Eq.refl true

private theorem verticesChecked1708 : (letI := codeOrder code1708; vertexVector code1708.Vertex) = vertices1708 :=
  vertexVector_of_increasing code1708 vertices1708 increasing1708

private theorem edgesChecked1708 : ((orderedEdges code1708) == edges1708) = true := Eq.refl true

private theorem adjRaw1708 : ((predecessorsFrom code1708 vertices1708 edges1708).toList == adj1708.toList) = true := Eq.refl true

private theorem adjChecked1708 : (letI := codeOrder code1708; indexedPredecessors code1708.graph) = adj1708 := by
  rw [← predecessorsFrom_eq, verticesChecked1708, beq_iff_eq.mp edgesChecked1708]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1708)

private theorem serial1708 : serialCode code1708 = [19, 289, 305, 560, 566] := Eq.refl [19, 289, 305, 560, 566]

private theorem decoded1708 : decodeKey 4 [19, 289, 305, 560, 566] = some code1708 := by
  rw [← serial1708]
  exact decodeKey_serial code1708 (by decide) (by decide +kernel)

private def code1709 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 1, 5].get⟩

private def adj1709 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 10], [2, 4], [8, 9, 14], [2, 3], [2, 6], [4, 6], [4, 11], [10, 12], [11, 13], [12, 14], [6, 13]]

private def witness1709 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 2), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (0, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (4, 2), (5, 1), (5, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (3, 1), (6, 2), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 2), (5, 3), (2, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (1, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1709 : Vector Nat 15 := #v[0, 78, 262, 144, 161, 128, 161, 198, 128, 43, 90, 50, 31, 50, 90]

private theorem bfs1709 : bfsCheck 15 (adjData adj1709) (witnessData witness1709) = true := Eq.refl true

private theorem scores1709 : scoresCheck 15 6 (witnessData witness1709) scaled1709.toList = true := Eq.refl true

private theorem margin1709 : marginCheck 15 (adjData adj1709) scaled1709.toList = true := Eq.refl true

private def vertices1709 : Vector code1709.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1709.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1709.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1709.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1709.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1709.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1709.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1709.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1709.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1709.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1709.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1709.extra 4))⟩]

private def edges1709 : List (code1709.Vertex × code1709.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1709.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1709.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1709.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1709.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1709.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1709.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1709.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1709.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1709.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1709.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1709.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1709.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1709.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1709.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1709.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1709.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1709.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1709.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1709.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1709.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1709.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1709.extra 4))⟩, Sum.inl 3)]

private theorem increasing1709 : MostafaCompact.increasing (vertices1709.toList.map (vertexKey code1709)) = true := Eq.refl true

private theorem verticesChecked1709 : (letI := codeOrder code1709; vertexVector code1709.Vertex) = vertices1709 :=
  vertexVector_of_increasing code1709 vertices1709 increasing1709

private theorem edgesChecked1709 : ((orderedEdges code1709) == edges1709) = true := Eq.refl true

private theorem adjRaw1709 : ((predecessorsFrom code1709 vertices1709 edges1709).toList == adj1709.toList) = true := Eq.refl true

private theorem adjChecked1709 : (letI := codeOrder code1709; indexedPredecessors code1709.graph) = adj1709 := by
  rw [← predecessorsFrom_eq, verticesChecked1709, beq_iff_eq.mp edgesChecked1709]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1709)

private theorem serial1709 : serialCode code1709 = [19, 289, 305, 561, 565] := Eq.refl [19, 289, 305, 561, 565]

private theorem decoded1709 : decodeKey 4 [19, 289, 305, 561, 565] = some code1709 := by
  rw [← serial1709]
  exact decodeKey_serial code1709 (by decide) (by decide +kernel)

private def code1710 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 2, 4].get⟩

private def adj1710 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 11], [2, 4], [8, 10, 14], [2, 3], [2, 6], [4, 10], [6, 9], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1710 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (7, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1710 : Vector Nat 15 := #v[0, 26, 90, 48, 51, 44, 51, 66, 44, 11, 11, 23, 11, 11, 23]

private theorem bfs1710 : bfsCheck 15 (adjData adj1710) (witnessData witness1710) = true := Eq.refl true

private theorem scores1710 : scoresCheck 15 2 (witnessData witness1710) scaled1710.toList = true := Eq.refl true

private theorem margin1710 : marginCheck 15 (adjData adj1710) scaled1710.toList = true := Eq.refl true

private def vertices1710 : Vector code1710.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1710.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1710.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1710.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1710.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1710.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1710.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1710.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1710.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1710.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1710.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1710.extra 4))⟩]

private def edges1710 : List (code1710.Vertex × code1710.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1710.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1710.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1710.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1710.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1710.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1710.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1710.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1710.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1710.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1710.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1710.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1710.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1710.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1710.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1710.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1710.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1710.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1710.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1710.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1710.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1710.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1710.extra 4))⟩, Sum.inl 3)]

private theorem increasing1710 : MostafaCompact.increasing (vertices1710.toList.map (vertexKey code1710)) = true := Eq.refl true

private theorem verticesChecked1710 : (letI := codeOrder code1710; vertexVector code1710.Vertex) = vertices1710 :=
  vertexVector_of_increasing code1710 vertices1710 increasing1710

private theorem edgesChecked1710 : ((orderedEdges code1710) == edges1710) = true := Eq.refl true

private theorem adjRaw1710 : ((predecessorsFrom code1710 vertices1710 edges1710).toList == adj1710.toList) = true := Eq.refl true

private theorem adjChecked1710 : (letI := codeOrder code1710; indexedPredecessors code1710.graph) = adj1710 := by
  rw [← predecessorsFrom_eq, verticesChecked1710, beq_iff_eq.mp edgesChecked1710]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1710)

private theorem serial1710 : serialCode code1710 = [19, 289, 305, 562, 564] := Eq.refl [19, 289, 305, 562, 564]

private theorem decoded1710 : decodeKey 4 [19, 289, 305, 562, 564] = some code1710 := by
  rw [← serial1710]
  exact decodeKey_serial code1710 (by decide) (by decide +kernel)

private def code1711 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 3, 3].get⟩

private def adj1711 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 12], [2, 4], [8, 11, 14], [2, 3], [2, 6], [4, 10], [9, 11], [6, 10], [4, 13], [12, 14], [6, 13]]

private def witness1711 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (8, 2), (7, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (4, 3), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 3), (3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (2, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (1, 1), (4, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1711 : Vector Nat 15 := #v[0, 78, 272, 144, 153, 134, 153, 198, 134, 50, 32, 50, 50, 32, 50]

private theorem bfs1711 : bfsCheck 15 (adjData adj1711) (witnessData witness1711) = true := Eq.refl true

private theorem scores1711 : scoresCheck 15 6 (witnessData witness1711) scaled1711.toList = true := Eq.refl true

private theorem margin1711 : marginCheck 15 (adjData adj1711) scaled1711.toList = true := Eq.refl true

private def vertices1711 : Vector code1711.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1711.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1711.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1711.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1711.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1711.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1711.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1711.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1711.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1711.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1711.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1711.extra 4))⟩]

private def edges1711 : List (code1711.Vertex × code1711.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1711.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1711.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1711.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1711.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1711.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1711.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1711.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1711.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1711.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1711.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1711.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1711.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1711.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1711.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1711.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1711.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1711.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1711.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1711.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1711.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1711.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1711.extra 4))⟩, Sum.inl 3)]

private theorem increasing1711 : MostafaCompact.increasing (vertices1711.toList.map (vertexKey code1711)) = true := Eq.refl true

private theorem verticesChecked1711 : (letI := codeOrder code1711; vertexVector code1711.Vertex) = vertices1711 :=
  vertexVector_of_increasing code1711 vertices1711 increasing1711

private theorem edgesChecked1711 : ((orderedEdges code1711) == edges1711) = true := Eq.refl true

private theorem adjRaw1711 : ((predecessorsFrom code1711 vertices1711 edges1711).toList == adj1711.toList) = true := Eq.refl true

private theorem adjChecked1711 : (letI := codeOrder code1711; indexedPredecessors code1711.graph) = adj1711 := by
  rw [← predecessorsFrom_eq, verticesChecked1711, beq_iff_eq.mp edgesChecked1711]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1711)

private theorem serial1711 : serialCode code1711 = [19, 289, 305, 563, 563] := Eq.refl [19, 289, 305, 563, 563]

private theorem decoded1711 : decodeKey 4 [19, 289, 305, 563, 563] = some code1711 := by
  rw [← serial1711]
  exact decodeKey_serial code1711 (by decide) (by decide +kernel)

private def code1712 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 2, 0, 5].get⟩

private def adj1712 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 10], [2, 4], [4, 9, 14], [2, 3], [2, 9], [6, 8], [4, 11], [10, 12], [11, 13], [12, 14], [6, 13]]

private def witness1712 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (3, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (2, 1), (6, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1712 : Vector Nat 15 := #v[0, 26, 86, 48, 72, 58, 52, 66, 26, 26, 34, 18, 6, 10, 26]

private theorem bfs1712 : bfsCheck 15 (adjData adj1712) (witnessData witness1712) = true := Eq.refl true

private theorem scores1712 : scoresCheck 15 2 (witnessData witness1712) scaled1712.toList = true := Eq.refl true

private theorem margin1712 : marginCheck 15 (adjData adj1712) scaled1712.toList = true := Eq.refl true

private def vertices1712 : Vector code1712.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1712.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1712.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1712.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1712.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1712.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1712.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1712.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1712.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1712.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1712.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1712.extra 4))⟩]

private def edges1712 : List (code1712.Vertex × code1712.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1712.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1712.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1712.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1712.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1712.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1712.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1712.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1712.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1712.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1712.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1712.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1712.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1712.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1712.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1712.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1712.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1712.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1712.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1712.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1712.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1712.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1712.extra 4))⟩, Sum.inl 3)]

private theorem increasing1712 : MostafaCompact.increasing (vertices1712.toList.map (vertexKey code1712)) = true := Eq.refl true

private theorem verticesChecked1712 : (letI := codeOrder code1712; vertexVector code1712.Vertex) = vertices1712 :=
  vertexVector_of_increasing code1712 vertices1712 increasing1712

private theorem edgesChecked1712 : ((orderedEdges code1712) == edges1712) = true := Eq.refl true

private theorem adjRaw1712 : ((predecessorsFrom code1712 vertices1712 edges1712).toList == adj1712.toList) = true := Eq.refl true

private theorem adjChecked1712 : (letI := codeOrder code1712; indexedPredecessors code1712.graph) = adj1712 := by
  rw [← predecessorsFrom_eq, verticesChecked1712, beq_iff_eq.mp edgesChecked1712]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1712)

private theorem serial1712 : serialCode code1712 = [19, 289, 306, 560, 565] := Eq.refl [19, 289, 306, 560, 565]

private theorem decoded1712 : decodeKey 4 [19, 289, 306, 560, 565] = some code1712 := by
  rw [← serial1712]
  exact decodeKey_serial code1712 (by decide) (by decide +kernel)

private def code1713 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 2, 1, 4].get⟩

private def adj1713 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 10, 11], [2, 4], [9, 10, 14], [2, 3], [2, 9], [6, 8], [4, 6], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1713 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (2, 1), (6, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1713 : Vector Nat 15 := #v[0, 26, 89, 48, 58, 50, 42, 66, 37, 34, 14, 26, 13, 9, 18]

private theorem bfs1713 : bfsCheck 15 (adjData adj1713) (witnessData witness1713) = true := Eq.refl true

private theorem scores1713 : scoresCheck 15 2 (witnessData witness1713) scaled1713.toList = true := Eq.refl true

private theorem margin1713 : marginCheck 15 (adjData adj1713) scaled1713.toList = true := Eq.refl true

private def vertices1713 : Vector code1713.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1713.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1713.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1713.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1713.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1713.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1713.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1713.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1713.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1713.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1713.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1713.extra 4))⟩]

private def edges1713 : List (code1713.Vertex × code1713.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1713.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1713.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1713.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1713.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1713.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1713.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1713.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1713.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1713.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1713.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1713.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1713.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1713.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1713.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1713.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1713.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1713.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1713.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1713.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1713.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1713.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1713.extra 4))⟩, Sum.inl 3)]

private theorem increasing1713 : MostafaCompact.increasing (vertices1713.toList.map (vertexKey code1713)) = true := Eq.refl true

private theorem verticesChecked1713 : (letI := codeOrder code1713; vertexVector code1713.Vertex) = vertices1713 :=
  vertexVector_of_increasing code1713 vertices1713 increasing1713

private theorem edgesChecked1713 : ((orderedEdges code1713) == edges1713) = true := Eq.refl true

private theorem adjRaw1713 : ((predecessorsFrom code1713 vertices1713 edges1713).toList == adj1713.toList) = true := Eq.refl true

private theorem adjChecked1713 : (letI := codeOrder code1713; indexedPredecessors code1713.graph) = adj1713 := by
  rw [← predecessorsFrom_eq, verticesChecked1713, beq_iff_eq.mp edgesChecked1713]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1713)

private theorem serial1713 : serialCode code1713 = [19, 289, 306, 561, 564] := Eq.refl [19, 289, 306, 561, 564]

private theorem decoded1713 : decodeKey 4 [19, 289, 306, 561, 564] = some code1713 := by
  rw [← serial1713]
  exact decodeKey_serial code1713 (by decide) (by decide +kernel)

private def code1714 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 2, 2, 3].get⟩

private def adj1714 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 10, 12], [2, 4], [9, 11, 14], [2, 3], [2, 9], [6, 8], [4, 11], [6, 10], [4, 13], [12, 14], [6, 13]]

private def witness1714 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (4, 2), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1714 : Vector Nat 15 := #v[0, 26, 91, 48, 55, 51, 39, 66, 39, 35, 15, 11, 20, 10, 12]

private theorem bfs1714 : bfsCheck 15 (adjData adj1714) (witnessData witness1714) = true := Eq.refl true

private theorem scores1714 : scoresCheck 15 2 (witnessData witness1714) scaled1714.toList = true := Eq.refl true

private theorem margin1714 : marginCheck 15 (adjData adj1714) scaled1714.toList = true := Eq.refl true

private def vertices1714 : Vector code1714.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1714.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1714.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1714.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1714.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1714.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1714.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1714.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1714.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1714.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1714.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1714.extra 4))⟩]

private def edges1714 : List (code1714.Vertex × code1714.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1714.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1714.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1714.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1714.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1714.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1714.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1714.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1714.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1714.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1714.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1714.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1714.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1714.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1714.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1714.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1714.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1714.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1714.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1714.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1714.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1714.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1714.extra 4))⟩, Sum.inl 3)]

private theorem increasing1714 : MostafaCompact.increasing (vertices1714.toList.map (vertexKey code1714)) = true := Eq.refl true

private theorem verticesChecked1714 : (letI := codeOrder code1714; vertexVector code1714.Vertex) = vertices1714 :=
  vertexVector_of_increasing code1714 vertices1714 increasing1714

private theorem edgesChecked1714 : ((orderedEdges code1714) == edges1714) = true := Eq.refl true

private theorem adjRaw1714 : ((predecessorsFrom code1714 vertices1714 edges1714).toList == adj1714.toList) = true := Eq.refl true

private theorem adjChecked1714 : (letI := codeOrder code1714; indexedPredecessors code1714.graph) = adj1714 := by
  rw [← predecessorsFrom_eq, verticesChecked1714, beq_iff_eq.mp edgesChecked1714]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1714)

private theorem serial1714 : serialCode code1714 = [19, 289, 306, 562, 563] := Eq.refl [19, 289, 306, 562, 563]

private theorem decoded1714 : decodeKey 4 [19, 289, 306, 562, 563] = some code1714 := by
  rw [← serial1714]
  exact decodeKey_serial code1714 (by decide) (by decide +kernel)

private def code1715 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 3, 0, 4].get⟩

private def adj1715 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 11], [2, 4], [4, 10, 14], [2, 3], [2, 9], [8, 10], [6, 9], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1715 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (3, 2), (5, 1), (5, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 2), (4, 2), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1715 : Vector Nat 15 := #v[0, 26, 90, 48, 76, 66, 48, 66, 22, 18, 18, 26, 10, 6, 18]

private theorem bfs1715 : bfsCheck 15 (adjData adj1715) (witnessData witness1715) = true := Eq.refl true

private theorem scores1715 : scoresCheck 15 2 (witnessData witness1715) scaled1715.toList = true := Eq.refl true

private theorem margin1715 : marginCheck 15 (adjData adj1715) scaled1715.toList = true := Eq.refl true

private def vertices1715 : Vector code1715.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1715.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1715.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1715.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1715.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1715.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1715.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1715.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1715.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1715.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1715.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1715.extra 4))⟩]

private def edges1715 : List (code1715.Vertex × code1715.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1715.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1715.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1715.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1715.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1715.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1715.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1715.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1715.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1715.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1715.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1715.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1715.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1715.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1715.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1715.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1715.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1715.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1715.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1715.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1715.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1715.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1715.extra 4))⟩, Sum.inl 3)]

private theorem increasing1715 : MostafaCompact.increasing (vertices1715.toList.map (vertexKey code1715)) = true := Eq.refl true

private theorem verticesChecked1715 : (letI := codeOrder code1715; vertexVector code1715.Vertex) = vertices1715 :=
  vertexVector_of_increasing code1715 vertices1715 increasing1715

private theorem edgesChecked1715 : ((orderedEdges code1715) == edges1715) = true := Eq.refl true

private theorem adjRaw1715 : ((predecessorsFrom code1715 vertices1715 edges1715).toList == adj1715.toList) = true := Eq.refl true

private theorem adjChecked1715 : (letI := codeOrder code1715; indexedPredecessors code1715.graph) = adj1715 := by
  rw [← predecessorsFrom_eq, verticesChecked1715, beq_iff_eq.mp edgesChecked1715]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1715)

private theorem serial1715 : serialCode code1715 = [19, 289, 307, 560, 564] := Eq.refl [19, 289, 307, 560, 564]

private theorem decoded1715 : decodeKey 4 [19, 289, 307, 560, 564] = some code1715 := by
  rw [← serial1715]
  exact decodeKey_serial code1715 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1704).take 12 = [[19, 288, 309, 560, 563], [19, 288, 309, 561, 562], [19, 288, 310, 560, 562], [19, 288, 310, 561, 561], [19, 289, 305, 560, 566], [19, 289, 305, 561, 565], [19, 289, 305, 562, 564], [19, 289, 305, 563, 563], [19, 289, 306, 560, 565], [19, 289, 306, 561, 564], [19, 289, 306, 562, 563], [19, 289, 307, 560, 564]] :=
  Eq.refl [[19, 288, 309, 560, 563], [19, 288, 309, 561, 562], [19, 288, 310, 560, 562], [19, 288, 310, 561, 561], [19, 289, 305, 560, 566], [19, 289, 305, 561, 565], [19, 289, 305, 562, 564], [19, 289, 305, 563, 563], [19, 289, 306, 560, 565], [19, 289, 306, 561, 564], [19, 289, 306, 562, 563], [19, 289, 307, 560, 564]]

theorem slice1704 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1704 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1704 (MostafaFinal.strict_of_compact code1704 adj1704 witness1704
    scaled1704 2 adjChecked1704.symm bfs1704 scores1704 margin1704)
  (scoresOn_cons decoded1705 (MostafaFinal.strict_of_compact code1705 adj1705 witness1705
    scaled1705 2 adjChecked1705.symm bfs1705 scores1705 margin1705)
  (scoresOn_cons decoded1706 (MostafaFinal.strict_of_compact code1706 adj1706 witness1706
    scaled1706 2 adjChecked1706.symm bfs1706 scores1706 margin1706)
  (scoresOn_cons decoded1707 (MostafaFinal.strict_of_compact code1707 adj1707 witness1707
    scaled1707 6 adjChecked1707.symm bfs1707 scores1707 margin1707)
  (scoresOn_cons decoded1708 (MostafaFinal.strict_of_compact code1708 adj1708 witness1708
    scaled1708 2 adjChecked1708.symm bfs1708 scores1708 margin1708)
  (scoresOn_cons decoded1709 (MostafaFinal.strict_of_compact code1709 adj1709 witness1709
    scaled1709 6 adjChecked1709.symm bfs1709 scores1709 margin1709)
  (scoresOn_cons decoded1710 (MostafaFinal.strict_of_compact code1710 adj1710 witness1710
    scaled1710 2 adjChecked1710.symm bfs1710 scores1710 margin1710)
  (scoresOn_cons decoded1711 (MostafaFinal.strict_of_compact code1711 adj1711 witness1711
    scaled1711 6 adjChecked1711.symm bfs1711 scores1711 margin1711)
  (scoresOn_cons decoded1712 (MostafaFinal.strict_of_compact code1712 adj1712 witness1712
    scaled1712 2 adjChecked1712.symm bfs1712 scores1712 margin1712)
  (scoresOn_cons decoded1713 (MostafaFinal.strict_of_compact code1713 adj1713 witness1713
    scaled1713 2 adjChecked1713.symm bfs1713 scores1713 margin1713)
  (scoresOn_cons decoded1714 (MostafaFinal.strict_of_compact code1714 adj1714 witness1714
    scaled1714 2 adjChecked1714.symm bfs1714 scores1714 margin1714)
  (scoresOn_cons decoded1715 (MostafaFinal.strict_of_compact code1715 adj1715 witness1715
    scaled1715 2 adjChecked1715.symm bfs1715 scores1715 margin1715)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1704N12
