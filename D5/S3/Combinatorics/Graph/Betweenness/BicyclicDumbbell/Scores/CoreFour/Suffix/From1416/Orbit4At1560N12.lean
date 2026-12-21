/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1560N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1560 through 1571. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1560N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1560 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 4, 4].get⟩

private def adj1560 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 11], [6, 10, 14], [2, 6], [4, 5], [3, 8], [7, 9], [8, 10], [4, 9], [3, 12], [11, 13], [12, 14], [4, 13]]

private def witness1560 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1560 : Vector Nat 15 := #v[0, 26, 66, 64, 48, 32, 30, 29, 21, 17, 21, 29, 21, 17, 21]

private theorem bfs1560 : bfsCheck 15 (adjData adj1560) (witnessData witness1560) = true := Eq.refl true

private theorem scores1560 : scoresCheck 15 2 (witnessData witness1560) scaled1560.toList = true := Eq.refl true

private theorem margin1560 : marginCheck 15 (adjData adj1560) scaled1560.toList = true := Eq.refl true

private def vertices1560 : Vector code1560.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1560.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1560.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1560.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1560.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1560.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1560.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1560.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1560.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1560.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1560.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1560.extra 4))⟩]

private def edges1560 : List (code1560.Vertex × code1560.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1560.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1560.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1560.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1560.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1560.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1560.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1560.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1560.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1560.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1560.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1560.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1560.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1560.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1560.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1560.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1560.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1560.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1560.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1560.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1560.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1560.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1560.extra 4))⟩, Sum.inl 3)]

private theorem increasing1560 : MostafaCompact.increasing (vertices1560.toList.map (vertexKey code1560)) = true := Eq.refl true

private theorem verticesChecked1560 : (letI := codeOrder code1560; vertexVector code1560.Vertex) = vertices1560 :=
  vertexVector_of_increasing code1560 vertices1560 increasing1560

private theorem edgesChecked1560 : ((orderedEdges code1560) == edges1560) = true := Eq.refl true

private theorem adjRaw1560 : ((predecessorsFrom code1560 vertices1560 edges1560).toList == adj1560.toList) = true := Eq.refl true

private theorem adjChecked1560 : (letI := codeOrder code1560; indexedPredecessors code1560.graph) = adj1560 := by
  rw [← predecessorsFrom_eq, verticesChecked1560, beq_iff_eq.mp edgesChecked1560]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1560)

private theorem serial1560 : serialCode code1560 = [17, 288, 306, 564, 564] := Eq.refl [17, 288, 306, 564, 564]

private theorem decoded1560 : decodeKey 4 [17, 288, 306, 564, 564] = some code1560 := by
  rw [← serial1560]
  exact decodeKey_serial code1560 (by decide) (by decide +kernel)

private def code1561 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 0, 7].get⟩

private def adj1561 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 7, 14], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1561 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (4, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1561 : Vector Nat 15 := #v[0, 26, 66, 87, 67, 13, 9, 18, 44, 32, 20, 12, 16, 28, 40]

private theorem bfs1561 : bfsCheck 15 (adjData adj1561) (witnessData witness1561) = true := Eq.refl true

private theorem scores1561 : scoresCheck 15 2 (witnessData witness1561) scaled1561.toList = true := Eq.refl true

private theorem margin1561 : marginCheck 15 (adjData adj1561) scaled1561.toList = true := Eq.refl true

private def vertices1561 : Vector code1561.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1561.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1561.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1561.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1561.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1561.extra 4))⟩]

private def edges1561 : List (code1561.Vertex × code1561.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1561.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1561.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1561.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1561.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1561.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1561.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1561.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1561.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1561.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1561.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1561.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1561.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1561.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1561.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1561.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1561.extra 4))⟩, Sum.inl 3)]

private theorem increasing1561 : MostafaCompact.increasing (vertices1561.toList.map (vertexKey code1561)) = true := Eq.refl true

private theorem verticesChecked1561 : (letI := codeOrder code1561; vertexVector code1561.Vertex) = vertices1561 :=
  vertexVector_of_increasing code1561 vertices1561 increasing1561

private theorem edgesChecked1561 : ((orderedEdges code1561) == edges1561) = true := Eq.refl true

private theorem adjRaw1561 : ((predecessorsFrom code1561 vertices1561 edges1561).toList == adj1561.toList) = true := Eq.refl true

private theorem adjChecked1561 : (letI := codeOrder code1561; indexedPredecessors code1561.graph) = adj1561 := by
  rw [← predecessorsFrom_eq, verticesChecked1561, beq_iff_eq.mp edgesChecked1561]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1561)

private theorem serial1561 : serialCode code1561 = [17, 288, 307, 560, 567] := Eq.refl [17, 288, 307, 560, 567]

private theorem decoded1561 : decodeKey 4 [17, 288, 307, 560, 567] = some code1561 := by
  rw [← serial1561]
  exact decodeKey_serial code1561 (by decide) (by decide +kernel)

private def code1562 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 1, 6].get⟩

private def adj1562 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [7, 8, 14], [2, 6], [5, 7], [4, 6], [3, 4], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1562 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1562 : Vector Nat 15 := #v[0, 26, 66, 78, 54, 19, 15, 18, 36, 40, 28, 19, 15, 20, 32]

private theorem bfs1562 : bfsCheck 15 (adjData adj1562) (witnessData witness1562) = true := Eq.refl true

private theorem scores1562 : scoresCheck 15 2 (witnessData witness1562) scaled1562.toList = true := Eq.refl true

private theorem margin1562 : marginCheck 15 (adjData adj1562) scaled1562.toList = true := Eq.refl true

private def vertices1562 : Vector code1562.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1562.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1562.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1562.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1562.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1562.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1562.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1562.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1562.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1562.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1562.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1562.extra 4))⟩]

private def edges1562 : List (code1562.Vertex × code1562.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1562.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1562.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1562.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1562.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1562.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1562.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1562.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1562.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1562.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1562.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1562.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1562.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1562.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1562.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1562.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1562.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1562.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1562.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1562.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1562.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1562.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1562.extra 4))⟩, Sum.inl 3)]

private theorem increasing1562 : MostafaCompact.increasing (vertices1562.toList.map (vertexKey code1562)) = true := Eq.refl true

private theorem verticesChecked1562 : (letI := codeOrder code1562; vertexVector code1562.Vertex) = vertices1562 :=
  vertexVector_of_increasing code1562 vertices1562 increasing1562

private theorem edgesChecked1562 : ((orderedEdges code1562) == edges1562) = true := Eq.refl true

private theorem adjRaw1562 : ((predecessorsFrom code1562 vertices1562 edges1562).toList == adj1562.toList) = true := Eq.refl true

private theorem adjChecked1562 : (letI := codeOrder code1562; indexedPredecessors code1562.graph) = adj1562 := by
  rw [← predecessorsFrom_eq, verticesChecked1562, beq_iff_eq.mp edgesChecked1562]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1562)

private theorem serial1562 : serialCode code1562 = [17, 288, 307, 561, 566] := Eq.refl [17, 288, 307, 561, 566]

private theorem decoded1562 : decodeKey 4 [17, 288, 307, 561, 566] = some code1562 := by
  rw [← serial1562]
  exact decodeKey_serial code1562 (by decide) (by decide +kernel)

private def code1563 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 2, 5].get⟩

private def adj1563 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 10], [7, 9, 14], [2, 6], [5, 7], [4, 6], [3, 9], [4, 8], [3, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1563 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1563 : Vector Nat 15 := #v[0, 26, 68, 70, 46, 27, 23, 24, 27, 23, 36, 26, 20, 18, 24]

private theorem bfs1563 : bfsCheck 15 (adjData adj1563) (witnessData witness1563) = true := Eq.refl true

private theorem scores1563 : scoresCheck 15 2 (witnessData witness1563) scaled1563.toList = true := Eq.refl true

private theorem margin1563 : marginCheck 15 (adjData adj1563) scaled1563.toList = true := Eq.refl true

private def vertices1563 : Vector code1563.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1563.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1563.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1563.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1563.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1563.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1563.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1563.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1563.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1563.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1563.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1563.extra 4))⟩]

private def edges1563 : List (code1563.Vertex × code1563.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1563.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1563.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1563.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1563.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1563.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1563.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1563.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1563.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1563.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1563.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1563.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1563.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1563.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1563.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1563.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1563.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1563.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1563.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1563.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1563.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1563.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1563.extra 4))⟩, Sum.inl 3)]

private theorem increasing1563 : MostafaCompact.increasing (vertices1563.toList.map (vertexKey code1563)) = true := Eq.refl true

private theorem verticesChecked1563 : (letI := codeOrder code1563; vertexVector code1563.Vertex) = vertices1563 :=
  vertexVector_of_increasing code1563 vertices1563 increasing1563

private theorem edgesChecked1563 : ((orderedEdges code1563) == edges1563) = true := Eq.refl true

private theorem adjRaw1563 : ((predecessorsFrom code1563 vertices1563 edges1563).toList == adj1563.toList) = true := Eq.refl true

private theorem adjChecked1563 : (letI := codeOrder code1563; indexedPredecessors code1563.graph) = adj1563 := by
  rw [← predecessorsFrom_eq, verticesChecked1563, beq_iff_eq.mp edgesChecked1563]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1563)

private theorem serial1563 : serialCode code1563 = [17, 288, 307, 562, 565] := Eq.refl [17, 288, 307, 562, 565]

private theorem decoded1563 : decodeKey 4 [17, 288, 307, 562, 565] = some code1563 := by
  rw [← serial1563]
  exact decodeKey_serial code1563 (by decide) (by decide +kernel)

private def code1564 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 3, 4].get⟩

private def adj1564 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 11], [7, 10, 14], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [4, 9], [3, 12], [11, 13], [12, 14], [4, 13]]

private def witness1564 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1564 : Vector Nat 15 := #v[0, 26, 69, 66, 42, 31, 27, 27, 26, 20, 18, 31, 23, 19, 21]

private theorem bfs1564 : bfsCheck 15 (adjData adj1564) (witnessData witness1564) = true := Eq.refl true

private theorem scores1564 : scoresCheck 15 2 (witnessData witness1564) scaled1564.toList = true := Eq.refl true

private theorem margin1564 : marginCheck 15 (adjData adj1564) scaled1564.toList = true := Eq.refl true

private def vertices1564 : Vector code1564.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1564.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1564.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1564.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1564.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1564.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1564.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1564.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1564.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1564.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1564.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1564.extra 4))⟩]

private def edges1564 : List (code1564.Vertex × code1564.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1564.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1564.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1564.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1564.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1564.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1564.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1564.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1564.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1564.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1564.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1564.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1564.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1564.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1564.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1564.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1564.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1564.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1564.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1564.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1564.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1564.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1564.extra 4))⟩, Sum.inl 3)]

private theorem increasing1564 : MostafaCompact.increasing (vertices1564.toList.map (vertexKey code1564)) = true := Eq.refl true

private theorem verticesChecked1564 : (letI := codeOrder code1564; vertexVector code1564.Vertex) = vertices1564 :=
  vertexVector_of_increasing code1564 vertices1564 increasing1564

private theorem edgesChecked1564 : ((orderedEdges code1564) == edges1564) = true := Eq.refl true

private theorem adjRaw1564 : ((predecessorsFrom code1564 vertices1564 edges1564).toList == adj1564.toList) = true := Eq.refl true

private theorem adjChecked1564 : (letI := codeOrder code1564; indexedPredecessors code1564.graph) = adj1564 := by
  rw [← predecessorsFrom_eq, verticesChecked1564, beq_iff_eq.mp edgesChecked1564]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1564)

private theorem serial1564 : serialCode code1564 = [17, 288, 307, 563, 564] := Eq.refl [17, 288, 307, 563, 564]

private theorem decoded1564 : decodeKey 4 [17, 288, 307, 563, 564] = some code1564 := by
  rw [← serial1564]
  exact decodeKey_serial code1564 (by decide) (by decide +kernel)

private def code1565 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 0, 6].get⟩

private def adj1565 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 8, 14], [2, 6], [5, 7], [6, 8], [4, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1565 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 1), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1565 : Vector Nat 15 := #v[0, 26, 72, 87, 69, 20, 10, 12, 24, 39, 25, 13, 11, 21, 35]

private theorem bfs1565 : bfsCheck 15 (adjData adj1565) (witnessData witness1565) = true := Eq.refl true

private theorem scores1565 : scoresCheck 15 2 (witnessData witness1565) scaled1565.toList = true := Eq.refl true

private theorem margin1565 : marginCheck 15 (adjData adj1565) scaled1565.toList = true := Eq.refl true

private def vertices1565 : Vector code1565.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1565.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1565.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1565.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1565.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1565.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1565.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1565.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1565.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1565.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1565.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1565.extra 4))⟩]

private def edges1565 : List (code1565.Vertex × code1565.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1565.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1565.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1565.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1565.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1565.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1565.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1565.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1565.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1565.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1565.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1565.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1565.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1565.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1565.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1565.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1565.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1565.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1565.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1565.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1565.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1565.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1565.extra 4))⟩, Sum.inl 3)]

private theorem increasing1565 : MostafaCompact.increasing (vertices1565.toList.map (vertexKey code1565)) = true := Eq.refl true

private theorem verticesChecked1565 : (letI := codeOrder code1565; vertexVector code1565.Vertex) = vertices1565 :=
  vertexVector_of_increasing code1565 vertices1565 increasing1565

private theorem edgesChecked1565 : ((orderedEdges code1565) == edges1565) = true := Eq.refl true

private theorem adjRaw1565 : ((predecessorsFrom code1565 vertices1565 edges1565).toList == adj1565.toList) = true := Eq.refl true

private theorem adjChecked1565 : (letI := codeOrder code1565; indexedPredecessors code1565.graph) = adj1565 := by
  rw [← predecessorsFrom_eq, verticesChecked1565, beq_iff_eq.mp edgesChecked1565]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1565)

private theorem serial1565 : serialCode code1565 = [17, 288, 308, 560, 566] := Eq.refl [17, 288, 308, 560, 566]

private theorem decoded1565 : decodeKey 4 [17, 288, 308, 560, 566] = some code1565 := by
  rw [← serial1565]
  exact decodeKey_serial code1565 (by decide) (by decide +kernel)

private def code1566 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 1, 5].get⟩

private def adj1566 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 10], [8, 9, 14], [2, 6], [5, 7], [6, 8], [4, 7], [3, 4], [3, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1566 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 3), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 1), (6, 3), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1566 : Vector Nat 15 := #v[0, 78, 216, 233, 167, 77, 55, 53, 72, 112, 102, 65, 43, 47, 78]

private theorem bfs1566 : bfsCheck 15 (adjData adj1566) (witnessData witness1566) = true := Eq.refl true

private theorem scores1566 : scoresCheck 15 6 (witnessData witness1566) scaled1566.toList = true := Eq.refl true

private theorem margin1566 : marginCheck 15 (adjData adj1566) scaled1566.toList = true := Eq.refl true

private def vertices1566 : Vector code1566.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1566.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1566.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1566.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1566.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1566.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1566.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1566.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1566.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1566.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1566.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1566.extra 4))⟩]

private def edges1566 : List (code1566.Vertex × code1566.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1566.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1566.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1566.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1566.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1566.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1566.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1566.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1566.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1566.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1566.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1566.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1566.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1566.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1566.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1566.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1566.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1566.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1566.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1566.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1566.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1566.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1566.extra 4))⟩, Sum.inl 3)]

private theorem increasing1566 : MostafaCompact.increasing (vertices1566.toList.map (vertexKey code1566)) = true := Eq.refl true

private theorem verticesChecked1566 : (letI := codeOrder code1566; vertexVector code1566.Vertex) = vertices1566 :=
  vertexVector_of_increasing code1566 vertices1566 increasing1566

private theorem edgesChecked1566 : ((orderedEdges code1566) == edges1566) = true := Eq.refl true

private theorem adjRaw1566 : ((predecessorsFrom code1566 vertices1566 edges1566).toList == adj1566.toList) = true := Eq.refl true

private theorem adjChecked1566 : (letI := codeOrder code1566; indexedPredecessors code1566.graph) = adj1566 := by
  rw [← predecessorsFrom_eq, verticesChecked1566, beq_iff_eq.mp edgesChecked1566]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1566)

private theorem serial1566 : serialCode code1566 = [17, 288, 308, 561, 565] := Eq.refl [17, 288, 308, 561, 565]

private theorem decoded1566 : decodeKey 4 [17, 288, 308, 561, 565] = some code1566 := by
  rw [← serial1566]
  exact decodeKey_serial code1566 (by decide) (by decide +kernel)

private def code1567 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 2, 4].get⟩

private def adj1567 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [8, 10, 14], [2, 6], [5, 7], [6, 8], [4, 7], [3, 10], [4, 9], [3, 12], [11, 13], [12, 14], [4, 13]]

private def witness1567 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1567 : Vector Nat 15 := #v[0, 26, 72, 70, 44, 30, 24, 22, 24, 29, 25, 30, 21, 17, 20]

private theorem bfs1567 : bfsCheck 15 (adjData adj1567) (witnessData witness1567) = true := Eq.refl true

private theorem scores1567 : scoresCheck 15 2 (witnessData witness1567) scaled1567.toList = true := Eq.refl true

private theorem margin1567 : marginCheck 15 (adjData adj1567) scaled1567.toList = true := Eq.refl true

private def vertices1567 : Vector code1567.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1567.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1567.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1567.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1567.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1567.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1567.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1567.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1567.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1567.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1567.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1567.extra 4))⟩]

private def edges1567 : List (code1567.Vertex × code1567.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1567.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1567.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1567.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1567.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1567.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1567.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1567.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1567.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1567.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1567.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1567.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1567.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1567.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1567.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1567.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1567.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1567.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1567.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1567.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1567.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1567.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1567.extra 4))⟩, Sum.inl 3)]

private theorem increasing1567 : MostafaCompact.increasing (vertices1567.toList.map (vertexKey code1567)) = true := Eq.refl true

private theorem verticesChecked1567 : (letI := codeOrder code1567; vertexVector code1567.Vertex) = vertices1567 :=
  vertexVector_of_increasing code1567 vertices1567 increasing1567

private theorem edgesChecked1567 : ((orderedEdges code1567) == edges1567) = true := Eq.refl true

private theorem adjRaw1567 : ((predecessorsFrom code1567 vertices1567 edges1567).toList == adj1567.toList) = true := Eq.refl true

private theorem adjChecked1567 : (letI := codeOrder code1567; indexedPredecessors code1567.graph) = adj1567 := by
  rw [← predecessorsFrom_eq, verticesChecked1567, beq_iff_eq.mp edgesChecked1567]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1567)

private theorem serial1567 : serialCode code1567 = [17, 288, 308, 562, 564] := Eq.refl [17, 288, 308, 562, 564]

private theorem decoded1567 : decodeKey 4 [17, 288, 308, 562, 564] = some code1567 := by
  rw [← serial1567]
  exact decodeKey_serial code1567 (by decide) (by decide +kernel)

private def code1568 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 3, 3].get⟩

private def adj1568 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 12], [8, 11, 14], [2, 6], [5, 7], [6, 8], [4, 7], [3, 10], [9, 11], [4, 10], [3, 13], [12, 14], [4, 13]]

private def witness1568 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (7, 3), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (6, 3), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (5, 3), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 3), (6, 3), (5, 3), (4, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 3), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1568 : Vector Nat 15 := #v[0, 78, 218, 201, 121, 98, 80, 74, 78, 83, 65, 59, 83, 65, 59]

private theorem bfs1568 : bfsCheck 15 (adjData adj1568) (witnessData witness1568) = true := Eq.refl true

private theorem scores1568 : scoresCheck 15 6 (witnessData witness1568) scaled1568.toList = true := Eq.refl true

private theorem margin1568 : marginCheck 15 (adjData adj1568) scaled1568.toList = true := Eq.refl true

private def vertices1568 : Vector code1568.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1568.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1568.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1568.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1568.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1568.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1568.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1568.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1568.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1568.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1568.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1568.extra 4))⟩]

private def edges1568 : List (code1568.Vertex × code1568.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1568.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1568.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1568.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1568.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1568.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1568.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1568.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1568.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1568.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1568.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1568.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1568.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1568.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1568.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1568.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1568.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1568.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1568.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1568.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1568.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1568.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1568.extra 4))⟩, Sum.inl 3)]

private theorem increasing1568 : MostafaCompact.increasing (vertices1568.toList.map (vertexKey code1568)) = true := Eq.refl true

private theorem verticesChecked1568 : (letI := codeOrder code1568; vertexVector code1568.Vertex) = vertices1568 :=
  vertexVector_of_increasing code1568 vertices1568 increasing1568

private theorem edgesChecked1568 : ((orderedEdges code1568) == edges1568) = true := Eq.refl true

private theorem adjRaw1568 : ((predecessorsFrom code1568 vertices1568 edges1568).toList == adj1568.toList) = true := Eq.refl true

private theorem adjChecked1568 : (letI := codeOrder code1568; indexedPredecessors code1568.graph) = adj1568 := by
  rw [← predecessorsFrom_eq, verticesChecked1568, beq_iff_eq.mp edgesChecked1568]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1568)

private theorem serial1568 : serialCode code1568 = [17, 288, 308, 563, 563] := Eq.refl [17, 288, 308, 563, 563]

private theorem decoded1568 : decodeKey 4 [17, 288, 308, 563, 563] = some code1568 := by
  rw [← serial1568]
  exact decodeKey_serial code1568 (by decide) (by decide +kernel)

private def code1569 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 0, 5].get⟩

private def adj1569 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 9, 14], [2, 6], [5, 7], [6, 8], [7, 9], [4, 8], [3, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1569 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1569 : Vector Nat 15 := #v[0, 26, 77, 85, 69, 29, 17, 13, 19, 31, 32, 16, 6, 12, 28]

private theorem bfs1569 : bfsCheck 15 (adjData adj1569) (witnessData witness1569) = true := Eq.refl true

private theorem scores1569 : scoresCheck 15 2 (witnessData witness1569) scaled1569.toList = true := Eq.refl true

private theorem margin1569 : marginCheck 15 (adjData adj1569) scaled1569.toList = true := Eq.refl true

private def vertices1569 : Vector code1569.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1569.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1569.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1569.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1569.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1569.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1569.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1569.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1569.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1569.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1569.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1569.extra 4))⟩]

private def edges1569 : List (code1569.Vertex × code1569.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1569.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1569.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1569.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1569.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1569.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1569.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1569.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1569.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1569.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1569.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1569.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1569.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1569.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1569.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1569.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1569.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1569.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1569.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1569.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1569.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1569.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1569.extra 4))⟩, Sum.inl 3)]

private theorem increasing1569 : MostafaCompact.increasing (vertices1569.toList.map (vertexKey code1569)) = true := Eq.refl true

private theorem verticesChecked1569 : (letI := codeOrder code1569; vertexVector code1569.Vertex) = vertices1569 :=
  vertexVector_of_increasing code1569 vertices1569 increasing1569

private theorem edgesChecked1569 : ((orderedEdges code1569) == edges1569) = true := Eq.refl true

private theorem adjRaw1569 : ((predecessorsFrom code1569 vertices1569 edges1569).toList == adj1569.toList) = true := Eq.refl true

private theorem adjChecked1569 : (letI := codeOrder code1569; indexedPredecessors code1569.graph) = adj1569 := by
  rw [← predecessorsFrom_eq, verticesChecked1569, beq_iff_eq.mp edgesChecked1569]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1569)

private theorem serial1569 : serialCode code1569 = [17, 288, 309, 560, 565] := Eq.refl [17, 288, 309, 560, 565]

private theorem decoded1569 : decodeKey 4 [17, 288, 309, 560, 565] = some code1569 := by
  rw [← serial1569]
  exact decodeKey_serial code1569 (by decide) (by decide +kernel)

private def code1570 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 1, 4].get⟩

private def adj1570 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [9, 10, 14], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [4, 8], [3, 12], [11, 13], [12, 14], [4, 13]]

private def witness1570 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1570 : Vector Nat 15 := #v[0, 26, 76, 74, 54, 32, 23, 19, 20, 36, 28, 26, 15, 11, 18]

private theorem bfs1570 : bfsCheck 15 (adjData adj1570) (witnessData witness1570) = true := Eq.refl true

private theorem scores1570 : scoresCheck 15 2 (witnessData witness1570) scaled1570.toList = true := Eq.refl true

private theorem margin1570 : marginCheck 15 (adjData adj1570) scaled1570.toList = true := Eq.refl true

private def vertices1570 : Vector code1570.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1570.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1570.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1570.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1570.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1570.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1570.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1570.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1570.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1570.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1570.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1570.extra 4))⟩]

private def edges1570 : List (code1570.Vertex × code1570.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1570.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1570.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1570.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1570.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1570.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1570.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1570.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1570.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1570.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1570.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1570.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1570.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1570.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1570.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1570.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1570.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1570.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1570.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1570.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1570.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1570.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1570.extra 4))⟩, Sum.inl 3)]

private theorem increasing1570 : MostafaCompact.increasing (vertices1570.toList.map (vertexKey code1570)) = true := Eq.refl true

private theorem verticesChecked1570 : (letI := codeOrder code1570; vertexVector code1570.Vertex) = vertices1570 :=
  vertexVector_of_increasing code1570 vertices1570 increasing1570

private theorem edgesChecked1570 : ((orderedEdges code1570) == edges1570) = true := Eq.refl true

private theorem adjRaw1570 : ((predecessorsFrom code1570 vertices1570 edges1570).toList == adj1570.toList) = true := Eq.refl true

private theorem adjChecked1570 : (letI := codeOrder code1570; indexedPredecessors code1570.graph) = adj1570 := by
  rw [← predecessorsFrom_eq, verticesChecked1570, beq_iff_eq.mp edgesChecked1570]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1570)

private theorem serial1570 : serialCode code1570 = [17, 288, 309, 561, 564] := Eq.refl [17, 288, 309, 561, 564]

private theorem decoded1570 : decodeKey 4 [17, 288, 309, 561, 564] = some code1570 := by
  rw [← serial1570]
  exact decodeKey_serial code1570 (by decide) (by decide +kernel)

private def code1571 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 2, 3].get⟩

private def adj1571 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 12], [10, 11, 14], [2, 6], [5, 7], [6, 8], [7, 11], [3, 10], [4, 9], [4, 8], [3, 13], [12, 14], [4, 13]]

private def witness1571 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (7, 2), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (6, 2), (3, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (5, 2), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (1, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1571 : Vector Nat 15 := #v[0, 26, 76, 66, 42, 36, 28, 24, 24, 28, 24, 28, 24, 18, 16]

private theorem bfs1571 : bfsCheck 15 (adjData adj1571) (witnessData witness1571) = true := Eq.refl true

private theorem scores1571 : scoresCheck 15 2 (witnessData witness1571) scaled1571.toList = true := Eq.refl true

private theorem margin1571 : marginCheck 15 (adjData adj1571) scaled1571.toList = true := Eq.refl true

private def vertices1571 : Vector code1571.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1571.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1571.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1571.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1571.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1571.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1571.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1571.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1571.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1571.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1571.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1571.extra 4))⟩]

private def edges1571 : List (code1571.Vertex × code1571.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1571.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1571.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1571.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1571.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1571.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1571.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1571.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1571.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1571.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1571.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1571.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1571.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1571.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1571.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1571.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1571.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1571.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1571.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1571.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1571.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1571.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1571.extra 4))⟩, Sum.inl 3)]

private theorem increasing1571 : MostafaCompact.increasing (vertices1571.toList.map (vertexKey code1571)) = true := Eq.refl true

private theorem verticesChecked1571 : (letI := codeOrder code1571; vertexVector code1571.Vertex) = vertices1571 :=
  vertexVector_of_increasing code1571 vertices1571 increasing1571

private theorem edgesChecked1571 : ((orderedEdges code1571) == edges1571) = true := Eq.refl true

private theorem adjRaw1571 : ((predecessorsFrom code1571 vertices1571 edges1571).toList == adj1571.toList) = true := Eq.refl true

private theorem adjChecked1571 : (letI := codeOrder code1571; indexedPredecessors code1571.graph) = adj1571 := by
  rw [← predecessorsFrom_eq, verticesChecked1571, beq_iff_eq.mp edgesChecked1571]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1571)

private theorem serial1571 : serialCode code1571 = [17, 288, 309, 562, 563] := Eq.refl [17, 288, 309, 562, 563]

private theorem decoded1571 : decodeKey 4 [17, 288, 309, 562, 563] = some code1571 := by
  rw [← serial1571]
  exact decodeKey_serial code1571 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1560).take 12 = [[17, 288, 306, 564, 564], [17, 288, 307, 560, 567], [17, 288, 307, 561, 566], [17, 288, 307, 562, 565], [17, 288, 307, 563, 564], [17, 288, 308, 560, 566], [17, 288, 308, 561, 565], [17, 288, 308, 562, 564], [17, 288, 308, 563, 563], [17, 288, 309, 560, 565], [17, 288, 309, 561, 564], [17, 288, 309, 562, 563]] :=
  Eq.refl [[17, 288, 306, 564, 564], [17, 288, 307, 560, 567], [17, 288, 307, 561, 566], [17, 288, 307, 562, 565], [17, 288, 307, 563, 564], [17, 288, 308, 560, 566], [17, 288, 308, 561, 565], [17, 288, 308, 562, 564], [17, 288, 308, 563, 563], [17, 288, 309, 560, 565], [17, 288, 309, 561, 564], [17, 288, 309, 562, 563]]

theorem slice1560 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1560 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1560 (MostafaFinal.strict_of_compact code1560 adj1560 witness1560
    scaled1560 2 adjChecked1560.symm bfs1560 scores1560 margin1560)
  (scoresOn_cons decoded1561 (MostafaFinal.strict_of_compact code1561 adj1561 witness1561
    scaled1561 2 adjChecked1561.symm bfs1561 scores1561 margin1561)
  (scoresOn_cons decoded1562 (MostafaFinal.strict_of_compact code1562 adj1562 witness1562
    scaled1562 2 adjChecked1562.symm bfs1562 scores1562 margin1562)
  (scoresOn_cons decoded1563 (MostafaFinal.strict_of_compact code1563 adj1563 witness1563
    scaled1563 2 adjChecked1563.symm bfs1563 scores1563 margin1563)
  (scoresOn_cons decoded1564 (MostafaFinal.strict_of_compact code1564 adj1564 witness1564
    scaled1564 2 adjChecked1564.symm bfs1564 scores1564 margin1564)
  (scoresOn_cons decoded1565 (MostafaFinal.strict_of_compact code1565 adj1565 witness1565
    scaled1565 2 adjChecked1565.symm bfs1565 scores1565 margin1565)
  (scoresOn_cons decoded1566 (MostafaFinal.strict_of_compact code1566 adj1566 witness1566
    scaled1566 6 adjChecked1566.symm bfs1566 scores1566 margin1566)
  (scoresOn_cons decoded1567 (MostafaFinal.strict_of_compact code1567 adj1567 witness1567
    scaled1567 2 adjChecked1567.symm bfs1567 scores1567 margin1567)
  (scoresOn_cons decoded1568 (MostafaFinal.strict_of_compact code1568 adj1568 witness1568
    scaled1568 6 adjChecked1568.symm bfs1568 scores1568 margin1568)
  (scoresOn_cons decoded1569 (MostafaFinal.strict_of_compact code1569 adj1569 witness1569
    scaled1569 2 adjChecked1569.symm bfs1569 scores1569 margin1569)
  (scoresOn_cons decoded1570 (MostafaFinal.strict_of_compact code1570 adj1570 witness1570
    scaled1570 2 adjChecked1570.symm bfs1570 scores1570 margin1570)
  (scoresOn_cons decoded1571 (MostafaFinal.strict_of_compact code1571 adj1571 witness1571
    scaled1571 2 adjChecked1571.symm bfs1571 scores1571 margin1571)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1560N12
