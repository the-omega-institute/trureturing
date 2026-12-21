/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1572N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1572 through 1583. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1572N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1572 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 6, 0, 4].get⟩

private def adj1572 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 13, 14], [2, 6], [5, 7], [6, 8], [7, 9], [8, 14], [3, 11], [10, 12], [11, 13], [4, 12], [4, 9]]

private def witness1572 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled1572 : Vector Nat 15 := #v[0, 26, 80, 81, 67, 36, 24, 16, 16, 24, 24, 9, 7, 20, 36]

private theorem bfs1572 : bfsCheck 15 (adjData adj1572) (witnessData witness1572) = true := Eq.refl true

private theorem scores1572 : scoresCheck 15 2 (witnessData witness1572) scaled1572.toList = true := Eq.refl true

private theorem margin1572 : marginCheck 15 (adjData adj1572) scaled1572.toList = true := Eq.refl true

private def vertices1572 : Vector code1572.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1572.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1572.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1572.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1572.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1572.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1572.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1572.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1572.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1572.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1572.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1572.extra 2))⟩]

private def edges1572 : List (code1572.Vertex × code1572.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1572.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1572.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1572.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1572.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1572.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1572.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1572.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1572.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1572.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1572.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1572.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1572.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1572.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1572.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1572.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1572.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1572.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1572.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1572.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1572.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1572.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1572.extra 4))⟩, Sum.inl 3)]

private theorem increasing1572 : MostafaCompact.increasing (vertices1572.toList.map (vertexKey code1572)) = true := Eq.refl true

private theorem verticesChecked1572 : (letI := codeOrder code1572; vertexVector code1572.Vertex) = vertices1572 :=
  vertexVector_of_increasing code1572 vertices1572 increasing1572

private theorem edgesChecked1572 : ((orderedEdges code1572) == edges1572) = true := Eq.refl true

private theorem adjRaw1572 : ((predecessorsFrom code1572 vertices1572 edges1572).toList == adj1572.toList) = true := Eq.refl true

private theorem adjChecked1572 : (letI := codeOrder code1572; indexedPredecessors code1572.graph) = adj1572 := by
  rw [← predecessorsFrom_eq, verticesChecked1572, beq_iff_eq.mp edgesChecked1572]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1572)

private theorem serial1572 : serialCode code1572 = [17, 288, 310, 560, 564] := Eq.refl [17, 288, 310, 560, 564]

private theorem decoded1572 : decodeKey 4 [17, 288, 310, 560, 564] = some code1572 := by
  rw [← serial1572]
  exact decodeKey_serial code1572 (by decide) (by decide +kernel)

private def code1573 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 6, 1, 3].get⟩

private def adj1573 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [9, 13, 14], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [8, 14], [3, 12], [11, 13], [4, 12], [4, 10]]

private def witness1573 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 3), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (6, 3), (5, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 3), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (5, 2), (6, 3), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled1573 : Vector Nat 15 := #v[0, 78, 237, 209, 155, 117, 89, 70, 65, 106, 75, 59, 34, 41, 99]

private theorem bfs1573 : bfsCheck 15 (adjData adj1573) (witnessData witness1573) = true := Eq.refl true

private theorem scores1573 : scoresCheck 15 6 (witnessData witness1573) scaled1573.toList = true := Eq.refl true

private theorem margin1573 : marginCheck 15 (adjData adj1573) scaled1573.toList = true := Eq.refl true

private def vertices1573 : Vector code1573.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1573.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1573.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1573.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1573.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1573.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1573.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1573.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1573.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1573.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1573.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1573.extra 2))⟩]

private def edges1573 : List (code1573.Vertex × code1573.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1573.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1573.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1573.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1573.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1573.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1573.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1573.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1573.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1573.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1573.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1573.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1573.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1573.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1573.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1573.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1573.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1573.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1573.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1573.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1573.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1573.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1573.extra 4))⟩, Sum.inl 3)]

private theorem increasing1573 : MostafaCompact.increasing (vertices1573.toList.map (vertexKey code1573)) = true := Eq.refl true

private theorem verticesChecked1573 : (letI := codeOrder code1573; vertexVector code1573.Vertex) = vertices1573 :=
  vertexVector_of_increasing code1573 vertices1573 increasing1573

private theorem edgesChecked1573 : ((orderedEdges code1573) == edges1573) = true := Eq.refl true

private theorem adjRaw1573 : ((predecessorsFrom code1573 vertices1573 edges1573).toList == adj1573.toList) = true := Eq.refl true

private theorem adjChecked1573 : (letI := codeOrder code1573; indexedPredecessors code1573.graph) = adj1573 := by
  rw [← predecessorsFrom_eq, verticesChecked1573, beq_iff_eq.mp edgesChecked1573]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1573)

private theorem serial1573 : serialCode code1573 = [17, 288, 310, 561, 563] := Eq.refl [17, 288, 310, 561, 563]

private theorem decoded1573 : decodeKey 4 [17, 288, 310, 561, 563] = some code1573 := by
  rw [← serial1573]
  exact decodeKey_serial code1573 (by decide) (by decide +kernel)

private def code1574 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 6, 2, 2].get⟩

private def adj1574 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 12], [10, 13, 14], [2, 6], [5, 7], [6, 8], [7, 11], [3, 10], [4, 9], [8, 14], [3, 13], [4, 12], [4, 11]]

private def witness1574 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (7, 1), (4, 1), (5, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (6, 1), (3, 1), (4, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (5, 1), (2, 1), (3, 1), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 1), (5, 2), (1, 1), (2, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (0, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (5, 1), (2, 1), (5, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 2), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1574 : Vector Nat 15 := #v[0, 26, 78, 62, 42, 42, 34, 28, 26, 23, 19, 26, 23, 19, 30]

private theorem bfs1574 : bfsCheck 15 (adjData adj1574) (witnessData witness1574) = true := Eq.refl true

private theorem scores1574 : scoresCheck 15 2 (witnessData witness1574) scaled1574.toList = true := Eq.refl true

private theorem margin1574 : marginCheck 15 (adjData adj1574) scaled1574.toList = true := Eq.refl true

private def vertices1574 : Vector code1574.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1574.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1574.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1574.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1574.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1574.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1574.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1574.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1574.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1574.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1574.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1574.extra 2))⟩]

private def edges1574 : List (code1574.Vertex × code1574.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1574.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1574.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1574.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1574.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1574.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1574.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1574.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1574.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1574.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1574.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1574.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1574.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1574.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1574.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1574.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1574.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1574.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1574.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1574.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1574.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1574.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1574.extra 4))⟩, Sum.inl 3)]

private theorem increasing1574 : MostafaCompact.increasing (vertices1574.toList.map (vertexKey code1574)) = true := Eq.refl true

private theorem verticesChecked1574 : (letI := codeOrder code1574; vertexVector code1574.Vertex) = vertices1574 :=
  vertexVector_of_increasing code1574 vertices1574 increasing1574

private theorem edgesChecked1574 : ((orderedEdges code1574) == edges1574) = true := Eq.refl true

private theorem adjRaw1574 : ((predecessorsFrom code1574 vertices1574 edges1574).toList == adj1574.toList) = true := Eq.refl true

private theorem adjChecked1574 : (letI := codeOrder code1574; indexedPredecessors code1574.graph) = adj1574 := by
  rw [← predecessorsFrom_eq, verticesChecked1574, beq_iff_eq.mp edgesChecked1574]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1574)

private theorem serial1574 : serialCode code1574 = [17, 288, 310, 562, 562] := Eq.refl [17, 288, 310, 562, 562]

private theorem decoded1574 : decodeKey 4 [17, 288, 310, 562, 562] = some code1574 := by
  rw [← serial1574]
  exact decodeKey_serial code1574 (by decide) (by decide +kernel)

private def code1575 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 7, 0, 3].get⟩

private def adj1575 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 12, 14], [2, 6], [5, 7], [6, 8], [7, 9], [8, 13], [3, 11], [10, 12], [4, 11], [9, 14], [4, 13]]

private def witness1575 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 2), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 2), (6, 1), (5, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1575 : Vector Nat 15 := #v[0, 26, 82, 75, 63, 42, 32, 23, 19, 22, 14, 2, 10, 30, 40]

private theorem bfs1575 : bfsCheck 15 (adjData adj1575) (witnessData witness1575) = true := Eq.refl true

private theorem scores1575 : scoresCheck 15 2 (witnessData witness1575) scaled1575.toList = true := Eq.refl true

private theorem margin1575 : marginCheck 15 (adjData adj1575) scaled1575.toList = true := Eq.refl true

private def vertices1575 : Vector code1575.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1575.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1575.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1575.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1575.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1575.extra 2))⟩]

private def edges1575 : List (code1575.Vertex × code1575.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1575.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1575.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1575.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1575.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1575.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1575.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1575.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1575.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1575.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1575.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1575.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1575.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1575.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1575.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1575.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1575.extra 4))⟩, Sum.inl 3)]

private theorem increasing1575 : MostafaCompact.increasing (vertices1575.toList.map (vertexKey code1575)) = true := Eq.refl true

private theorem verticesChecked1575 : (letI := codeOrder code1575; vertexVector code1575.Vertex) = vertices1575 :=
  vertexVector_of_increasing code1575 vertices1575 increasing1575

private theorem edgesChecked1575 : ((orderedEdges code1575) == edges1575) = true := Eq.refl true

private theorem adjRaw1575 : ((predecessorsFrom code1575 vertices1575 edges1575).toList == adj1575.toList) = true := Eq.refl true

private theorem adjChecked1575 : (letI := codeOrder code1575; indexedPredecessors code1575.graph) = adj1575 := by
  rw [← predecessorsFrom_eq, verticesChecked1575, beq_iff_eq.mp edgesChecked1575]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1575)

private theorem serial1575 : serialCode code1575 = [17, 288, 311, 560, 563] := Eq.refl [17, 288, 311, 560, 563]

private theorem decoded1575 : decodeKey 4 [17, 288, 311, 560, 563] = some code1575 := by
  rw [← serial1575]
  exact decodeKey_serial code1575 (by decide) (by decide +kernel)

private def code1576 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 7, 1, 2].get⟩

private def adj1576 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [9, 12, 14], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [8, 13], [3, 12], [4, 11], [10, 14], [4, 13]]

private def witness1576 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (7, 1), (4, 1), (5, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 1), (3, 1), (4, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 1), (2, 1), (3, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (6, 2), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (6, 2), (5, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (4, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1576 : Vector Nat 15 := #v[0, 26, 80, 62, 46, 44, 36, 29, 25, 32, 24, 13, 9, 28, 36]

private theorem bfs1576 : bfsCheck 15 (adjData adj1576) (witnessData witness1576) = true := Eq.refl true

private theorem scores1576 : scoresCheck 15 2 (witnessData witness1576) scaled1576.toList = true := Eq.refl true

private theorem margin1576 : marginCheck 15 (adjData adj1576) scaled1576.toList = true := Eq.refl true

private def vertices1576 : Vector code1576.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1576.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1576.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1576.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1576.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1576.extra 2))⟩]

private def edges1576 : List (code1576.Vertex × code1576.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1576.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1576.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1576.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1576.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1576.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1576.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1576.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1576.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1576.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1576.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1576.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1576.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1576.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1576.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1576.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1576.extra 4))⟩, Sum.inl 3)]

private theorem increasing1576 : MostafaCompact.increasing (vertices1576.toList.map (vertexKey code1576)) = true := Eq.refl true

private theorem verticesChecked1576 : (letI := codeOrder code1576; vertexVector code1576.Vertex) = vertices1576 :=
  vertexVector_of_increasing code1576 vertices1576 increasing1576

private theorem edgesChecked1576 : ((orderedEdges code1576) == edges1576) = true := Eq.refl true

private theorem adjRaw1576 : ((predecessorsFrom code1576 vertices1576 edges1576).toList == adj1576.toList) = true := Eq.refl true

private theorem adjChecked1576 : (letI := codeOrder code1576; indexedPredecessors code1576.graph) = adj1576 := by
  rw [← predecessorsFrom_eq, verticesChecked1576, beq_iff_eq.mp edgesChecked1576]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1576)

private theorem serial1576 : serialCode code1576 = [17, 288, 311, 561, 562] := Eq.refl [17, 288, 311, 561, 562]

private theorem decoded1576 : decodeKey 4 [17, 288, 311, 561, 562] = some code1576 := by
  rw [← serial1576]
  exact decodeKey_serial code1576 (by decide) (by decide +kernel)

private def code1577 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 8, 0, 2].get⟩

private def adj1577 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 11, 14], [2, 6], [5, 7], [6, 8], [7, 9], [8, 12], [3, 11], [4, 10], [9, 13], [12, 14], [4, 13]]

private def witness1577 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (4, 1), (5, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (3, 1), (4, 2), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 2), (5, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (0, 1), (1, 1), (5, 2), (4, 2), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1577 : Vector Nat 15 := #v[0, 26, 82, 67, 57, 46, 38, 30, 24, 22, 7, 5, 26, 34, 42]

private theorem bfs1577 : bfsCheck 15 (adjData adj1577) (witnessData witness1577) = true := Eq.refl true

private theorem scores1577 : scoresCheck 15 2 (witnessData witness1577) scaled1577.toList = true := Eq.refl true

private theorem margin1577 : marginCheck 15 (adjData adj1577) scaled1577.toList = true := Eq.refl true

private def vertices1577 : Vector code1577.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1577.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1577.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1577.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1577.extra 2))⟩]

private def edges1577 : List (code1577.Vertex × code1577.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1577.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1577.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1577.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1577.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1577.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1577.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1577.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1577.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1577.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1577.extra 2))⟩), (Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1577.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1577.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1577.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1577.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1577.extra 4))⟩, Sum.inl 3)]

private theorem increasing1577 : MostafaCompact.increasing (vertices1577.toList.map (vertexKey code1577)) = true := Eq.refl true

private theorem verticesChecked1577 : (letI := codeOrder code1577; vertexVector code1577.Vertex) = vertices1577 :=
  vertexVector_of_increasing code1577 vertices1577 increasing1577

private theorem edgesChecked1577 : ((orderedEdges code1577) == edges1577) = true := Eq.refl true

private theorem adjRaw1577 : ((predecessorsFrom code1577 vertices1577 edges1577).toList == adj1577.toList) = true := Eq.refl true

private theorem adjChecked1577 : (letI := codeOrder code1577; indexedPredecessors code1577.graph) = adj1577 := by
  rw [← predecessorsFrom_eq, verticesChecked1577, beq_iff_eq.mp edgesChecked1577]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1577)

private theorem serial1577 : serialCode code1577 = [17, 288, 312, 560, 562] := Eq.refl [17, 288, 312, 560, 562]

private theorem decoded1577 : decodeKey 4 [17, 288, 312, 560, 562] = some code1577 := by
  rw [← serial1577]
  exact decodeKey_serial code1577 (by decide) (by decide +kernel)

private def code1578 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 8, 1, 1].get⟩

private def adj1578 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [9, 11, 14], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [8, 12], [3, 4], [10, 13], [12, 14], [4, 13]]

private def witness1578 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (7, 1), (4, 1), (8, 3), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 1), (3, 1), (7, 3), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 1), (2, 1), (6, 3), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (6, 3), (1, 1), (5, 2), (4, 2), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (4, 2), (5, 2), (6, 3), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 3), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (6, 3), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 2), (1, 1), (6, 2), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (0, 1), (5, 1), (2, 2), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 3), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (2, 2), (5, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(8, 3), (7, 3), (6, 3), (5, 2), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 1), (6, 3), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (5, 2), (6, 3), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1578 : Vector Nat 15 := #v[0, 78, 242, 177, 141, 142, 122, 102, 86, 62, 78, 62, 82, 98, 118]

private theorem bfs1578 : bfsCheck 15 (adjData adj1578) (witnessData witness1578) = true := Eq.refl true

private theorem scores1578 : scoresCheck 15 6 (witnessData witness1578) scaled1578.toList = true := Eq.refl true

private theorem margin1578 : marginCheck 15 (adjData adj1578) scaled1578.toList = true := Eq.refl true

private def vertices1578 : Vector code1578.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1578.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1578.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1578.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1578.extra 2))⟩]

private def edges1578 : List (code1578.Vertex × code1578.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1578.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1578.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1578.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1578.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1578.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1578.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1578.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1578.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1578.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1578.extra 2))⟩), (Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1578.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1578.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1578.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1578.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1578.extra 4))⟩, Sum.inl 3)]

private theorem increasing1578 : MostafaCompact.increasing (vertices1578.toList.map (vertexKey code1578)) = true := Eq.refl true

private theorem verticesChecked1578 : (letI := codeOrder code1578; vertexVector code1578.Vertex) = vertices1578 :=
  vertexVector_of_increasing code1578 vertices1578 increasing1578

private theorem edgesChecked1578 : ((orderedEdges code1578) == edges1578) = true := Eq.refl true

private theorem adjRaw1578 : ((predecessorsFrom code1578 vertices1578 edges1578).toList == adj1578.toList) = true := Eq.refl true

private theorem adjChecked1578 : (letI := codeOrder code1578; indexedPredecessors code1578.graph) = adj1578 := by
  rw [← predecessorsFrom_eq, verticesChecked1578, beq_iff_eq.mp edgesChecked1578]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1578)

private theorem serial1578 : serialCode code1578 = [17, 288, 312, 561, 561] := Eq.refl [17, 288, 312, 561, 561]

private theorem decoded1578 : decodeKey 4 [17, 288, 312, 561, 561] = some code1578 := by
  rw [← serial1578]
  exact decodeKey_serial code1578 (by decide) (by decide +kernel)

private def code1579 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 0, 8].get⟩

private def adj1579 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 6, 14], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1579 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (5, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 2), (6, 2), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1579 : Vector Nat 15 := #v[0, 26, 50, 65, 30, 65, 30, 46, 36, 26, 17, 17, 26, 36, 46]

private theorem bfs1579 : bfsCheck 15 (adjData adj1579) (witnessData witness1579) = true := Eq.refl true

private theorem scores1579 : scoresCheck 15 2 (witnessData witness1579) scaled1579.toList = true := Eq.refl true

private theorem margin1579 : marginCheck 15 (adjData adj1579) scaled1579.toList = true := Eq.refl true

private def vertices1579 : Vector code1579.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1579.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1579.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1579.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1579.extra 4))⟩]

private def edges1579 : List (code1579.Vertex × code1579.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1579.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1579.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1579.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1579.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1579.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1579.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1579.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1579.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1579.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1579.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1579.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1579.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1579.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1579.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1579.extra 4))⟩, Sum.inl 3)]

private theorem increasing1579 : MostafaCompact.increasing (vertices1579.toList.map (vertexKey code1579)) = true := Eq.refl true

private theorem verticesChecked1579 : (letI := codeOrder code1579; vertexVector code1579.Vertex) = vertices1579 :=
  vertexVector_of_increasing code1579 vertices1579 increasing1579

private theorem edgesChecked1579 : ((orderedEdges code1579) == edges1579) = true := Eq.refl true

private theorem adjRaw1579 : ((predecessorsFrom code1579 vertices1579 edges1579).toList == adj1579.toList) = true := Eq.refl true

private theorem adjChecked1579 : (letI := codeOrder code1579; indexedPredecessors code1579.graph) = adj1579 := by
  rw [← predecessorsFrom_eq, verticesChecked1579, beq_iff_eq.mp edgesChecked1579]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1579)

private theorem serial1579 : serialCode code1579 = [17, 289, 305, 560, 568] := Eq.refl [17, 289, 305, 560, 568]

private theorem decoded1579 : decodeKey 4 [17, 289, 305, 560, 568] = some code1579 := by
  rw [← serial1579]
  exact decodeKey_serial code1579 (by decide) (by decide +kernel)

private def code1580 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 1, 7].get⟩

private def adj1580 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [6, 7, 14], [2, 5], [3, 5], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1580 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 3), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (4, 1), (5, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 2), (6, 3), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1580 : Vector Nat 15 := #v[0, 78, 172, 179, 101, 179, 101, 70, 123, 93, 65, 52, 65, 93, 123]

private theorem bfs1580 : bfsCheck 15 (adjData adj1580) (witnessData witness1580) = true := Eq.refl true

private theorem scores1580 : scoresCheck 15 6 (witnessData witness1580) scaled1580.toList = true := Eq.refl true

private theorem margin1580 : marginCheck 15 (adjData adj1580) scaled1580.toList = true := Eq.refl true

private def vertices1580 : Vector code1580.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1580.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1580.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1580.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1580.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1580.extra 4))⟩]

private def edges1580 : List (code1580.Vertex × code1580.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1580.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1580.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1580.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1580.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1580.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1580.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1580.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1580.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1580.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1580.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1580.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1580.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1580.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1580.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1580.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1580.extra 4))⟩, Sum.inl 3)]

private theorem increasing1580 : MostafaCompact.increasing (vertices1580.toList.map (vertexKey code1580)) = true := Eq.refl true

private theorem verticesChecked1580 : (letI := codeOrder code1580; vertexVector code1580.Vertex) = vertices1580 :=
  vertexVector_of_increasing code1580 vertices1580 increasing1580

private theorem edgesChecked1580 : ((orderedEdges code1580) == edges1580) = true := Eq.refl true

private theorem adjRaw1580 : ((predecessorsFrom code1580 vertices1580 edges1580).toList == adj1580.toList) = true := Eq.refl true

private theorem adjChecked1580 : (letI := codeOrder code1580; indexedPredecessors code1580.graph) = adj1580 := by
  rw [← predecessorsFrom_eq, verticesChecked1580, beq_iff_eq.mp edgesChecked1580]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1580)

private theorem serial1580 : serialCode code1580 = [17, 289, 305, 561, 567] := Eq.refl [17, 289, 305, 561, 567]

private theorem decoded1580 : decodeKey 4 [17, 289, 305, 561, 567] = some code1580 := by
  rw [← serial1580]
  exact decodeKey_serial code1580 (by decide) (by decide +kernel)

private def code1581 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 2, 6].get⟩

private def adj1581 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 8, 14], [2, 5], [3, 8], [5, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1581 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1581 : Vector Nat 15 := #v[0, 26, 62, 56, 36, 56, 36, 18, 18, 36, 26, 18, 18, 26, 36]

private theorem bfs1581 : bfsCheck 15 (adjData adj1581) (witnessData witness1581) = true := Eq.refl true

private theorem scores1581 : scoresCheck 15 2 (witnessData witness1581) scaled1581.toList = true := Eq.refl true

private theorem margin1581 : marginCheck 15 (adjData adj1581) scaled1581.toList = true := Eq.refl true

private def vertices1581 : Vector code1581.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1581.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1581.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1581.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1581.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1581.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1581.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1581.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1581.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1581.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1581.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1581.extra 4))⟩]

private def edges1581 : List (code1581.Vertex × code1581.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1581.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1581.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1581.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1581.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1581.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1581.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1581.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1581.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1581.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1581.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1581.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1581.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1581.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1581.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1581.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1581.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1581.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1581.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1581.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1581.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1581.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1581.extra 4))⟩, Sum.inl 3)]

private theorem increasing1581 : MostafaCompact.increasing (vertices1581.toList.map (vertexKey code1581)) = true := Eq.refl true

private theorem verticesChecked1581 : (letI := codeOrder code1581; vertexVector code1581.Vertex) = vertices1581 :=
  vertexVector_of_increasing code1581 vertices1581 increasing1581

private theorem edgesChecked1581 : ((orderedEdges code1581) == edges1581) = true := Eq.refl true

private theorem adjRaw1581 : ((predecessorsFrom code1581 vertices1581 edges1581).toList == adj1581.toList) = true := Eq.refl true

private theorem adjChecked1581 : (letI := codeOrder code1581; indexedPredecessors code1581.graph) = adj1581 := by
  rw [← predecessorsFrom_eq, verticesChecked1581, beq_iff_eq.mp edgesChecked1581]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1581)

private theorem serial1581 : serialCode code1581 = [17, 289, 305, 562, 566] := Eq.refl [17, 289, 305, 562, 566]

private theorem decoded1581 : decodeKey 4 [17, 289, 305, 562, 566] = some code1581 := by
  rw [← serial1581]
  exact decodeKey_serial code1581 (by decide) (by decide +kernel)

private def code1582 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 3, 5].get⟩

private def adj1582 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 10], [2, 3], [6, 9, 14], [2, 5], [3, 8], [7, 9], [5, 8], [3, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1582 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 3), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 3), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1582 : Vector Nat 15 := #v[0, 78, 193, 169, 115, 169, 115, 61, 49, 61, 92, 64, 52, 64, 92]

private theorem bfs1582 : bfsCheck 15 (adjData adj1582) (witnessData witness1582) = true := Eq.refl true

private theorem scores1582 : scoresCheck 15 6 (witnessData witness1582) scaled1582.toList = true := Eq.refl true

private theorem margin1582 : marginCheck 15 (adjData adj1582) scaled1582.toList = true := Eq.refl true

private def vertices1582 : Vector code1582.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1582.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1582.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1582.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1582.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1582.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1582.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1582.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1582.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1582.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1582.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1582.extra 4))⟩]

private def edges1582 : List (code1582.Vertex × code1582.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1582.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1582.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1582.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1582.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1582.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1582.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1582.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1582.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1582.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1582.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1582.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1582.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1582.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1582.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1582.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1582.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1582.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1582.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1582.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1582.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1582.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1582.extra 4))⟩, Sum.inl 3)]

private theorem increasing1582 : MostafaCompact.increasing (vertices1582.toList.map (vertexKey code1582)) = true := Eq.refl true

private theorem verticesChecked1582 : (letI := codeOrder code1582; vertexVector code1582.Vertex) = vertices1582 :=
  vertexVector_of_increasing code1582 vertices1582 increasing1582

private theorem edgesChecked1582 : ((orderedEdges code1582) == edges1582) = true := Eq.refl true

private theorem adjRaw1582 : ((predecessorsFrom code1582 vertices1582 edges1582).toList == adj1582.toList) = true := Eq.refl true

private theorem adjChecked1582 : (letI := codeOrder code1582; indexedPredecessors code1582.graph) = adj1582 := by
  rw [← predecessorsFrom_eq, verticesChecked1582, beq_iff_eq.mp edgesChecked1582]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1582)

private theorem serial1582 : serialCode code1582 = [17, 289, 305, 563, 565] := Eq.refl [17, 289, 305, 563, 565]

private theorem decoded1582 : decodeKey 4 [17, 289, 305, 563, 565] = some code1582 := by
  rw [← serial1582]
  exact decodeKey_serial code1582 (by decide) (by decide +kernel)

private def code1583 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 4, 4].get⟩

private def adj1583 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 11], [2, 3], [6, 10, 14], [2, 5], [3, 8], [7, 9], [8, 10], [5, 9], [3, 12], [11, 13], [12, 14], [5, 13]]

private def witness1583 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1583 : Vector Nat 15 := #v[0, 26, 64, 56, 38, 56, 38, 25, 17, 17, 25, 25, 17, 17, 25]

private theorem bfs1583 : bfsCheck 15 (adjData adj1583) (witnessData witness1583) = true := Eq.refl true

private theorem scores1583 : scoresCheck 15 2 (witnessData witness1583) scaled1583.toList = true := Eq.refl true

private theorem margin1583 : marginCheck 15 (adjData adj1583) scaled1583.toList = true := Eq.refl true

private def vertices1583 : Vector code1583.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1583.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1583.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1583.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1583.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1583.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1583.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1583.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1583.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1583.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1583.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1583.extra 4))⟩]

private def edges1583 : List (code1583.Vertex × code1583.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1583.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1583.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1583.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1583.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1583.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1583.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1583.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1583.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1583.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1583.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1583.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1583.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1583.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1583.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1583.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1583.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1583.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1583.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1583.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1583.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1583.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1583.extra 4))⟩, Sum.inl 3)]

private theorem increasing1583 : MostafaCompact.increasing (vertices1583.toList.map (vertexKey code1583)) = true := Eq.refl true

private theorem verticesChecked1583 : (letI := codeOrder code1583; vertexVector code1583.Vertex) = vertices1583 :=
  vertexVector_of_increasing code1583 vertices1583 increasing1583

private theorem edgesChecked1583 : ((orderedEdges code1583) == edges1583) = true := Eq.refl true

private theorem adjRaw1583 : ((predecessorsFrom code1583 vertices1583 edges1583).toList == adj1583.toList) = true := Eq.refl true

private theorem adjChecked1583 : (letI := codeOrder code1583; indexedPredecessors code1583.graph) = adj1583 := by
  rw [← predecessorsFrom_eq, verticesChecked1583, beq_iff_eq.mp edgesChecked1583]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1583)

private theorem serial1583 : serialCode code1583 = [17, 289, 305, 564, 564] := Eq.refl [17, 289, 305, 564, 564]

private theorem decoded1583 : decodeKey 4 [17, 289, 305, 564, 564] = some code1583 := by
  rw [← serial1583]
  exact decodeKey_serial code1583 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1572).take 12 = [[17, 288, 310, 560, 564], [17, 288, 310, 561, 563], [17, 288, 310, 562, 562], [17, 288, 311, 560, 563], [17, 288, 311, 561, 562], [17, 288, 312, 560, 562], [17, 288, 312, 561, 561], [17, 289, 305, 560, 568], [17, 289, 305, 561, 567], [17, 289, 305, 562, 566], [17, 289, 305, 563, 565], [17, 289, 305, 564, 564]] :=
  Eq.refl [[17, 288, 310, 560, 564], [17, 288, 310, 561, 563], [17, 288, 310, 562, 562], [17, 288, 311, 560, 563], [17, 288, 311, 561, 562], [17, 288, 312, 560, 562], [17, 288, 312, 561, 561], [17, 289, 305, 560, 568], [17, 289, 305, 561, 567], [17, 289, 305, 562, 566], [17, 289, 305, 563, 565], [17, 289, 305, 564, 564]]

theorem slice1572 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1572 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1572 (MostafaFinal.strict_of_compact code1572 adj1572 witness1572
    scaled1572 2 adjChecked1572.symm bfs1572 scores1572 margin1572)
  (scoresOn_cons decoded1573 (MostafaFinal.strict_of_compact code1573 adj1573 witness1573
    scaled1573 6 adjChecked1573.symm bfs1573 scores1573 margin1573)
  (scoresOn_cons decoded1574 (MostafaFinal.strict_of_compact code1574 adj1574 witness1574
    scaled1574 2 adjChecked1574.symm bfs1574 scores1574 margin1574)
  (scoresOn_cons decoded1575 (MostafaFinal.strict_of_compact code1575 adj1575 witness1575
    scaled1575 2 adjChecked1575.symm bfs1575 scores1575 margin1575)
  (scoresOn_cons decoded1576 (MostafaFinal.strict_of_compact code1576 adj1576 witness1576
    scaled1576 2 adjChecked1576.symm bfs1576 scores1576 margin1576)
  (scoresOn_cons decoded1577 (MostafaFinal.strict_of_compact code1577 adj1577 witness1577
    scaled1577 2 adjChecked1577.symm bfs1577 scores1577 margin1577)
  (scoresOn_cons decoded1578 (MostafaFinal.strict_of_compact code1578 adj1578 witness1578
    scaled1578 6 adjChecked1578.symm bfs1578 scores1578 margin1578)
  (scoresOn_cons decoded1579 (MostafaFinal.strict_of_compact code1579 adj1579 witness1579
    scaled1579 2 adjChecked1579.symm bfs1579 scores1579 margin1579)
  (scoresOn_cons decoded1580 (MostafaFinal.strict_of_compact code1580 adj1580 witness1580
    scaled1580 6 adjChecked1580.symm bfs1580 scores1580 margin1580)
  (scoresOn_cons decoded1581 (MostafaFinal.strict_of_compact code1581 adj1581 witness1581
    scaled1581 2 adjChecked1581.symm bfs1581 scores1581 margin1581)
  (scoresOn_cons decoded1582 (MostafaFinal.strict_of_compact code1582 adj1582 witness1582
    scaled1582 6 adjChecked1582.symm bfs1582 scores1582 margin1582)
  (scoresOn_cons decoded1583 (MostafaFinal.strict_of_compact code1583 adj1583 witness1583
    scaled1583 2 adjChecked1583.symm bfs1583 scores1583 margin1583)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1572N12
